use std::collections::HashMap;

use tir::builtin::{
    FloatType, IntegerType, ModuleEndOpBuilder as BuiltinModuleEndOpBuilder,
    ModuleOp as BuiltinModuleOp, ModuleOpBuilder as BuiltinModuleOpBuilder, UnitType,
};
use tir::cfg::{BranchOpBuilder, CondBranchOpBuilder, target_expr};
use tir::func::{FuncOp, FuncOpBuilder};
use tir::vector::VectorType;
use tir::{
    BlockHandle, Context, ExprId, ExprView, InsertionPoint, Operation, RegionHandle, TypeId,
    ValueId,
};

use super::*;

const MAGIC: u32 = 0x0723_0203;

type Result<T> = std::result::Result<T, String>;

pub fn write_binary(_context: &Context, _root: &BuiltinModuleOp) -> Result<Vec<u8>> {
    Err("SPIR-V binary emission is unavailable during the IR migration".into())
}

pub fn read_binary(context: &Context, bytes: &[u8]) -> Result<BuiltinModuleOp> {
    if !bytes.len().is_multiple_of(4) {
        return Err("SPIR-V binary length is not a multiple of four".into());
    }
    let words = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word))
        .collect::<Vec<_>>();
    Reader::new(context, &words)?.read()
}

#[derive(Clone)]
struct RawInst {
    opcode: u16,
    operands: Vec<u32>,
}

struct Reader<'a> {
    context: &'a Context,
    version: u32,
    instructions: Vec<RawInst>,
    names: HashMap<u32, String>,
    decorations: HashMap<u32, Vec<(u32, Vec<u32>)>>,
    types: HashMap<u32, TypeId>,
    function_types: HashMap<u32, (u32, Vec<u32>)>,
    values: HashMap<u32, ValueId>,
}

impl<'a> Reader<'a> {
    fn new(context: &'a Context, words: &[u32]) -> Result<Self> {
        if words.len() < 5 || words[0] != MAGIC {
            return Err("invalid SPIR-V header".into());
        }
        let mut instructions = Vec::new();
        let mut offset = 5;
        while offset < words.len() {
            let word_count = (words[offset] >> 16) as usize;
            let opcode = words[offset] as u16;
            if word_count == 0 || offset + word_count > words.len() {
                return Err("invalid SPIR-V instruction length".into());
            }
            instructions.push(RawInst {
                opcode,
                operands: words[offset + 1..offset + word_count].to_vec(),
            });
            offset += word_count;
        }
        Ok(Self {
            context,
            version: words[1],
            instructions,
            names: HashMap::new(),
            decorations: HashMap::new(),
            types: HashMap::new(),
            function_types: HashMap::new(),
            values: HashMap::new(),
        })
    }

    fn read(mut self) -> Result<BuiltinModuleOp> {
        self.collect_metadata()?;
        self.collect_types()?;
        let root_region = RegionHandle::create(self.context);
        let root_block = BlockHandle::create(self.context, vec![]);
        root_region.add_block(root_block.id());
        let root = BuiltinModuleOpBuilder::new(self.context)
            .region(root_region.id())
            .build(InsertionPoint::Root);
        let region = RegionHandle::create(self.context);
        let block = BlockHandle::create(self.context, vec![]);
        region.add_block(block.id());
        ModuleOpBuilder::new(self.context)
            .str(&version_string(self.version))
            .str(&self.addressing_model()?)
            .str(&self.memory_model()?)
            .region(region.id())
            .build(root.body().end());
        let body = block;
        for inst in self.instructions.clone() {
            if inst.opcode == 17 {
                CapabilityOpBuilder::new(self.context)
                    .str(capability_name(inst.operands[0])?)
                    .build(body.end());
            }
        }
        self.read_globals(&body)?;
        self.read_entries(&body)?;
        self.read_functions(&body)?;
        ModuleEndOpBuilder::new(self.context).build(body.end());
        BuiltinModuleEndOpBuilder::new(self.context).build(root.body().end());
        Ok(root)
    }

    fn collect_metadata(&mut self) -> Result<()> {
        for inst in &self.instructions {
            match inst.opcode {
                5 => {
                    self.names
                        .insert(inst.operands[0], decode_string(&inst.operands[1..])?);
                }
                71 => {
                    self.decorations
                        .entry(inst.operands[0])
                        .or_default()
                        .push((inst.operands[1], inst.operands[2..].to_vec()));
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn collect_types(&mut self) -> Result<()> {
        for inst in self.instructions.clone() {
            let o = &inst.operands;
            let ty = match inst.opcode {
                19 => Some(UnitType::new(self.context)),
                20 => Some(IntegerType::new(self.context, 1)),
                21 => Some(IntegerType::new(self.context, u64::from(o[1]))),
                22 => Some(match o[1] {
                    16 => FloatType::f16(self.context),
                    32 => FloatType::f32(self.context),
                    64 => FloatType::f64(self.context),
                    width => return Err(format!("unsupported float width {width}")),
                }),
                23 => Some(VectorType::fixed(self.context, self.type_ref(o[1])?, o[2])),
                29 => {
                    let stride = self
                        .decoration_literal(o[0], 6)
                        .ok_or("OpTypeRuntimeArray requires ArrayStride")?;
                    Some(RuntimeArrayType::new(
                        self.context,
                        self.type_ref(o[1])?,
                        stride,
                    ))
                }
                32 => Some(PointerType::new(
                    self.context,
                    self.type_ref(o[2])?,
                    storage_class(o[1])?,
                )),
                33 => {
                    self.function_types.insert(o[0], (o[1], o[2..].to_vec()));
                    None
                }
                _ => None,
            };
            if let Some(ty) = ty {
                self.types.insert(o[0], ty);
            }
        }
        Ok(())
    }

    fn read_globals(&mut self, body: &BlockHandle) -> Result<()> {
        for inst in self
            .instructions
            .clone()
            .into_iter()
            .filter(|inst| inst.opcode == 59)
        {
            let o = inst.operands;
            let ty = self.type_ref(o[0])?;
            let id = o[1];
            let name = self
                .names
                .get(&id)
                .cloned()
                .unwrap_or_else(|| format!("global_{id}"));
            let storage = storage_class(o[2])?;
            let decorations = self.ir_decorations(id)?;
            let op = GlobalVariableOpBuilder::new(self.context)
                .str(&name)
                .str(storage.name())
                .list(decorations)
                .result_type(ty)
                .build(body.end());
            self.values.insert(id, op.result());
        }
        Ok(())
    }

    fn read_entries(&self, body: &BlockHandle) -> Result<()> {
        for inst in &self.instructions {
            if inst.opcode == 15 {
                let (name, used) = decode_string_with_len(&inst.operands[2..])?;
                let interfaces: Vec<ExprId> = inst.operands[2 + used..]
                    .iter()
                    .map(|id| {
                        let s = self
                            .names
                            .get(id)
                            .cloned()
                            .unwrap_or_else(|| format!("global_{id}"));
                        let sym = self.context.intern(&s);
                        self.context.expr(ExprView::String(sym))
                    })
                    .collect();
                EntryPointOpBuilder::new(self.context)
                    .str(execution_model_name(inst.operands[0])?)
                    .str(&name)
                    .list(interfaces)
                    .build(body.end());
            } else if inst.opcode == 16 {
                let function = self
                    .names
                    .get(&inst.operands[0])
                    .cloned()
                    .unwrap_or_else(|| format!("function_{}", inst.operands[0]));
                let values: Vec<ExprId> = inst.operands[2..]
                    .iter()
                    .map(|v| self.context.expr(ExprView::Int(i64::from(*v))))
                    .collect();
                ExecutionModeOpBuilder::new(self.context)
                    .str(&function)
                    .str(execution_mode_name(inst.operands[1])?)
                    .list(values)
                    .build(body.end());
            }
        }
        Ok(())
    }

    fn read_functions(&mut self, body: &BlockHandle) -> Result<()> {
        // A constant is declared once for the module; each function spells
        // the ones it reads at its entry, where a value of its own can stand.
        let first_function = self
            .instructions
            .iter()
            .position(|inst| inst.opcode == 54)
            .unwrap_or(self.instructions.len());
        let constants: Vec<RawInst> = self.instructions[..first_function]
            .iter()
            .filter(|inst| inst.opcode == 43)
            .cloned()
            .collect();
        let mut index = 0;
        while index < self.instructions.len() {
            if self.instructions[index].opcode != 54 {
                index += 1;
                continue;
            }
            let start = index;
            while self.instructions[index].opcode != 56 {
                index += 1;
            }
            let mut chunk = self.instructions[start..=index].to_vec();
            let read: Vec<RawInst> = constants
                .iter()
                .filter(|constant| {
                    chunk
                        .iter()
                        .any(|inst| inst.operands.iter().any(|&id| id == constant.operands[1]))
                })
                .cloned()
                .collect();
            if let Some(label) = chunk.iter().position(|inst| inst.opcode == 248) {
                chunk.splice(label + 1..label + 1, read);
            }
            self.read_function(&chunk, body.end())?;
            index += 1;
        }
        Ok(())
    }

    fn read_function(
        &mut self,
        instructions: &[RawInst],
        insertion: tir::InsertionPoint,
    ) -> Result<FuncOp> {
        let header = &instructions[0].operands;
        let return_type = self.type_ref(header[0])?;
        let function_id = header[1];
        let name = self
            .names
            .get(&function_id)
            .cloned()
            .unwrap_or_else(|| format!("function_{function_id}"));
        let mut args = Vec::new();
        for inst in instructions.iter().filter(|inst| inst.opcode == 55) {
            let value = self
                .context
                .builder()
                .create_value(self.type_ref(inst.operands[0])?, None);
            self.values.insert(inst.operands[1], value.id());
            args.push(value);
        }
        let parameter_types: Vec<_> = args.iter().map(tir::Value::ty).collect();
        let region = tir::RegionHandle::create(self.context);
        let labels = instructions
            .iter()
            .filter(|inst| inst.opcode == 248)
            .map(|inst| inst.operands[0])
            .collect::<Vec<_>>();
        if labels.is_empty() {
            return Err("SPIR-V function has no OpLabel".into());
        }
        let mut blocks = HashMap::new();
        let mut phis: HashMap<u32, Vec<RawInst>> = HashMap::new();
        let mut current_label = None;
        for inst in instructions {
            if inst.opcode == 248 {
                current_label = Some(inst.operands[0]);
            } else if inst.opcode == 245 {
                phis.entry(current_label.ok_or("OpPhi before OpLabel")?)
                    .or_default()
                    .push(inst.clone());
            }
        }
        for (position, label) in labels.iter().enumerate() {
            let mut block_args = if position == 0 {
                std::mem::take(&mut args)
            } else {
                Vec::new()
            };
            for phi in phis.get(label).into_iter().flatten() {
                let value = self
                    .context
                    .builder()
                    .create_value(self.type_ref(phi.operands[0])?, None);
                self.values.insert(phi.operands[1], value.id());
                block_args.push(value);
            }
            let block = tir::BlockHandle::create(self.context, block_args);
            region.add_block(block.id());
            blocks.insert(*label, block);
        }
        let mut current_label = labels[0];
        for inst in instructions {
            if inst.opcode == 248 {
                current_label = inst.operands[0];
                continue;
            }
            let block = blocks[&current_label].clone();
            let o = &inst.operands;
            let (_op_id, result) = match inst.opcode {
                43 => {
                    let ty = self.type_ref(o[0])?;
                    let op = ConstantOpBuilder::new(self.context)
                        .operand(decode_constant(self.context, ty, &o[2..])?)
                        .result_type(ty)
                        .build(block.end());
                    (op.id(), Some((o[1], op.result())))
                }
                61 => {
                    let op = LoadOpBuilder::new(self.context)
                        .val(self.value_ref(o[2])?)
                        .result_type(self.type_ref(o[0])?)
                        .build(block.end());
                    (op.id(), Some((o[1], op.result())))
                }
                62 => {
                    let op = StoreOpBuilder::new(self.context)
                        .val(self.value_ref(o[0])?)
                        .val(self.value_ref(o[1])?)
                        .build(block.end());
                    (op.id(), None)
                }
                65 => {
                    let mut b = AccessChainOpBuilder::new(self.context).val(self.value_ref(o[2])?);
                    for id in &o[3..] {
                        b = b.val(self.value_ref(*id)?);
                    }
                    let op = b.result_type(self.type_ref(o[0])?).build(block.end());
                    (op.id(), Some((o[1], op.result())))
                }
                81 => {
                    let indices: Vec<ExprId> = o[3..]
                        .iter()
                        .map(|v| self.context.expr(ExprView::Int(i64::from(*v))))
                        .collect();
                    let op = CompositeExtractOpBuilder::new(self.context)
                        .val(self.value_ref(o[2])?)
                        .list(indices)
                        .result_type(self.type_ref(o[0])?)
                        .build(block.end());
                    (op.id(), Some((o[1], op.result())))
                }
                224 => {
                    let op = ControlBarrierOpBuilder::new(self.context)
                        .val(self.value_ref(o[0])?)
                        .val(self.value_ref(o[1])?)
                        .val(self.value_ref(o[2])?)
                        .build(block.end());
                    (op.id(), None)
                }
                225 => {
                    let op = MemoryBarrierOpBuilder::new(self.context)
                        .val(self.value_ref(o[0])?)
                        .val(self.value_ref(o[1])?)
                        .build(block.end());
                    (op.id(), None)
                }
                249 => {
                    let args = phi_edge_values(&phis, o[0], current_label)
                        .into_iter()
                        .map(|id| self.value_ref(id))
                        .collect::<Result<Vec<_>>>()?;
                    (
                        BranchOpBuilder::new(self.context)
                            .operand(target_expr(self.context, blocks[&o[0]].id(), &args))
                            .build(block.end())
                            .id(),
                        None,
                    )
                }
                250 => {
                    let true_args = phi_edge_values(&phis, o[1], current_label)
                        .into_iter()
                        .map(|id| self.value_ref(id))
                        .collect::<Result<Vec<_>>>()?;
                    let false_args = phi_edge_values(&phis, o[2], current_label)
                        .into_iter()
                        .map(|id| self.value_ref(id))
                        .collect::<Result<Vec<_>>>()?;
                    (
                        CondBranchOpBuilder::new(self.context)
                            .val(self.value_ref(o[0])?)
                            .operand(target_expr(self.context, blocks[&o[1]].id(), &true_args))
                            .operand(target_expr(self.context, blocks[&o[2]].id(), &false_args))
                            .build(block.end())
                            .id(),
                        None,
                    )
                }
                253 => (
                    ReturnOpBuilder::new(self.context)
                        .option(None)
                        .build(block.end())
                        .id(),
                    None,
                ),
                254 => {
                    let val = self.context.expr(ExprView::Val(self.value_ref(o[0])?));
                    (
                        ReturnOpBuilder::new(self.context)
                            .option(Some(val))
                            .build(block.end())
                            .id(),
                        None,
                    )
                }
                // Merge instructions describe the structure the blocks
                // already have; a caller asking for it restructures.
                54 | 55 | 56 | 245 | 246 | 247 => continue,
                opcode => {
                    if o.len() < 2 {
                        return Err(format!("unsupported SPIR-V opcode {opcode}"));
                    }
                    let values = o[2..]
                        .iter()
                        .map(|id| self.value_ref(*id))
                        .collect::<Result<Vec<_>>>()?;
                    let (id, result) = build_generated(
                        self.context,
                        opcode,
                        &values,
                        self.type_ref(o[0])?,
                        block.end(),
                    )
                    .ok_or_else(|| format!("unsupported SPIR-V opcode {opcode}"))?;
                    (id, Some((o[1], result)))
                }
            };
            if let Some((spirv_id, value)) = result {
                self.values.insert(spirv_id, value);
            }
        }
        Ok(FuncOpBuilder::new(self.context)
            .str(&name)
            .ty(return_type)
            .region(region.id())
            .result_type(tir::builtin::FnType::new(
                self.context,
                &parameter_types,
                return_type,
            ))
            .build(insertion))
    }

    fn type_ref(&self, id: u32) -> Result<TypeId> {
        self.types
            .get(&id)
            .copied()
            .ok_or_else(|| format!("unknown type %{id}"))
    }
    fn value_ref(&self, id: u32) -> Result<ValueId> {
        self.values
            .get(&id)
            .copied()
            .ok_or_else(|| format!("unknown value %{id}"))
    }
    fn decoration_literal(&self, id: u32, decoration: u32) -> Option<u32> {
        self.decorations
            .get(&id)?
            .iter()
            .find(|item| item.0 == decoration)?
            .1
            .first()
            .copied()
    }
    fn addressing_model(&self) -> Result<String> {
        let value = self
            .instructions
            .iter()
            .find(|i| i.opcode == 14)
            .ok_or("missing OpMemoryModel")?
            .operands[0];
        Ok(addressing_name(value)?.into())
    }
    fn memory_model(&self) -> Result<String> {
        let value = self
            .instructions
            .iter()
            .find(|i| i.opcode == 14)
            .ok_or("missing OpMemoryModel")?
            .operands[1];
        Ok(memory_model_name(value)?.into())
    }
    fn ir_decorations(&self, id: u32) -> Result<Vec<ExprId>> {
        let mut result = Vec::new();
        let ctor = self.context.intern("spirv.decoration");
        for (decoration, operands) in self.decorations.get(&id).into_iter().flatten() {
            let entry = match *decoration {
                11 => {
                    let k = self.context.intern("builtin");
                    let v = self.context.intern(builtin_name(operands[0])?);
                    Some(vec![
                        self.context.expr(ExprView::String(k)),
                        self.context.expr(ExprView::String(v)),
                    ])
                }
                33 => {
                    let k = self.context.intern("binding");
                    Some(vec![
                        self.context.expr(ExprView::String(k)),
                        self.context.expr(ExprView::Int(i64::from(operands[0]))),
                    ])
                }
                34 => {
                    let k = self.context.intern("descriptor_set");
                    Some(vec![
                        self.context.expr(ExprView::String(k)),
                        self.context.expr(ExprView::Int(i64::from(operands[0]))),
                    ])
                }
                _ => None,
            };
            if let Some(args) = entry {
                result.push(self.context.expr(ExprView::Term {
                    name: ctor,
                    args: args.into(),
                }));
            }
        }
        Ok(result)
    }
}

fn phi_edge_values(phis: &HashMap<u32, Vec<RawInst>>, target: u32, predecessor: u32) -> Vec<u32> {
    phis.get(&target)
        .into_iter()
        .flatten()
        .filter_map(|phi| {
            phi.operands[2..]
                .as_chunks::<2>()
                .0
                .iter()
                .find(|pair| pair[1] == predecessor)
                .map(|pair| pair[0])
        })
        .collect()
}

fn decode_string(words: &[u32]) -> Result<String> {
    Ok(decode_string_with_len(words)?.0)
}
fn decode_string_with_len(words: &[u32]) -> Result<(String, usize)> {
    let bytes = words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    let end = bytes
        .iter()
        .position(|b| *b == 0)
        .ok_or("unterminated SPIR-V string")?;
    let value =
        String::from_utf8(bytes[..end].to_vec()).map_err(|_| "invalid UTF-8 in SPIR-V string")?;
    Ok((value, (end + 1).div_ceil(4)))
}
fn decode_constant(context: &Context, ty: TypeId, words: &[u32]) -> Result<ExprId> {
    let ctor = context.intern("spirv.const");
    let inner = if let Some(i) = IntegerType::view(context, ty) {
        let bits = u64::from(words[0]) | words.get(1).map(|v| u64::from(*v) << 32).unwrap_or(0);
        if i.width() == 1 {
            context.expr(ExprView::Bool(bits != 0))
        } else {
            context.expr(ExprView::Bits(tir::utils::APInt::new(i.width(), bits)))
        }
    } else if let Some(f) = FloatType::view(context, ty) {
        if f.exp_width() == 8 {
            context.expr(ExprView::Bits(tir::utils::APInt::new(
                32,
                u64::from(words[0]),
            )))
        } else {
            let bits = u64::from(words[0]) | (u64::from(words[1]) << 32);
            context.expr(ExprView::Bits(tir::utils::APInt::new(64, bits)))
        }
    } else {
        return Err("unsupported constant type".into());
    };
    Ok(context.expr(ExprView::Term {
        name: ctor,
        args: vec![inner].into(),
    }))
}

fn version_string(word: u32) -> String {
    format!("{}.{}", word >> 16, (word >> 8) & 0xff)
}

macro_rules! names { ($number:ident, $name:ident, {$($text:literal => $value:literal),+ $(,)?}) => { fn $name(value: u32) -> Result<&'static str> { Ok(match value { $($value => $text,)+ _ => return Err(format!("unsupported {} {value}", stringify!($name))) }) } }; }
names!(addressing_number, addressing_name, {"Logical" => 0, "Physical32" => 1, "Physical64" => 2});
names!(memory_model_number, memory_model_name, {"Simple" => 0, "GLSL450" => 1, "OpenCL" => 2, "Vulkan" => 3});
names!(capability_number, capability_name, {"Matrix" => 0, "Shader" => 1, "Addresses" => 4, "Linkage" => 5, "Kernel" => 6, "Int64" => 11, "Int64Atomics" => 12, "ImageBasic" => 13, "Float64" => 10, "Int16" => 22, "Int8" => 39});
names!(execution_model_number, execution_model_name, {"GLCompute" => 5, "Kernel" => 6});
names!(execution_mode_number, execution_mode_name, {"LocalSize" => 17, "LocalSizeHint" => 18, "ContractionOff" => 31});
names!(storage_class_number, storage_class_name, {"UniformConstant" => 0, "Input" => 1, "Uniform" => 2, "Output" => 3, "Workgroup" => 4, "CrossWorkgroup" => 5, "Private" => 6, "Function" => 7, "Generic" => 8, "PushConstant" => 9, "AtomicCounter" => 10, "Image" => 11, "StorageBuffer" => 12, "PhysicalStorageBuffer" => 5349});
fn storage_class(value: u32) -> Result<StorageClass> {
    StorageClass::parse(storage_class_name(value)?)
        .ok_or_else(|| format!("unsupported storage class {value}"))
}
names!(builtin_number, builtin_name, {"Position" => 0, "WorkgroupSize" => 25, "WorkgroupId" => 26, "LocalInvocationId" => 27, "GlobalInvocationId" => 28, "LocalInvocationIndex" => 29, "NumWorkgroups" => 24});
