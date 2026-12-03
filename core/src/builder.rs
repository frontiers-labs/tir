use std::{
    cell::{Cell, RefCell, RefMut},
    collections::HashMap,
    sync::atomic::AtomicU32,
};

use tir_egglog::{Database, EGraph, Value as EggValue};

use crate::{
    BlockId, InsertionPoint, NewOp, OpHandle, OpId, RegionId, TypeId, Value, ValueId,
    attributes::AttributeValue,
    db::{
        self, attribute_store,
        keys::Keys,
        records::{BlockRow, Defines, OperationRow, Place, Placement, Record, RegionRow, ValueRow},
    },
    parse::Span,
    ty::Terms,
    view::IrView,
};

#[allow(dead_code)]
mod fixups {
    include!(concat!(env!("OUT_DIR"), "/fixups.rs"));
}

/// Construction and mutation handle for the IR relations.
#[derive(Clone, Copy)]
pub struct IrBuilder<'a> {
    engine: &'a RefCell<EGraph>,
    keys: &'a Keys,
    terms: &'a Terms,
    next_id: &'a AtomicU32,
    origin: &'a Cell<Option<Span>>,
}

impl<'a> IrBuilder<'a> {
    pub(crate) fn new(
        engine: &'a RefCell<EGraph>,
        keys: &'a Keys,
        terms: &'a Terms,
        next_id: &'a AtomicU32,
        origin: &'a Cell<Option<Span>>,
    ) -> Self {
        Self {
            engine,
            keys,
            terms,
            next_id,
            origin,
        }
    }

    fn database_mut(&self) -> RefMut<'_, Database> {
        RefMut::map(self.engine.borrow_mut(), EGraph::database_mut)
    }

    fn view(&self) -> IrView<'_> {
        IrView::new(self.engine, self.keys, self.terms)
    }

    fn fresh_op(&self) -> OpId {
        let sort = self.keys.op_sort;
        OpId::new(self.database_mut().fresh(sort).raw())
    }

    fn fresh_value(&self) -> ValueId {
        let sort = self.keys.value_sort;
        ValueId::from_number(self.database_mut().fresh(sort).raw())
    }

    fn fresh_region(&self) -> RegionId {
        let sort = self.keys.region_sort;
        RegionId::new(self.database_mut().fresh(sort).raw())
    }

    fn fresh_block(&self) -> BlockId {
        let sort = self.keys.block_sort;
        BlockId::new(self.database_mut().fresh(sort).raw())
    }

    fn set_attribute(&self, owner: EggValue, name: &str, value: AttributeValue) {
        let width = attribute_store::opaque_pointer_width(self.terms, &value);
        let mut db = self.database_mut();
        let handle = db.base(attribute_store::encode_id(&db, self.next_id, value, width));
        let name_val = db.base(name.to_owned());
        db::put_row(
            &mut db,
            self.keys.attribute_table,
            2,
            &[owner, name_val, handle],
        );
    }

    fn intern_operand_class(&self, db: &mut tir_egglog::Database, value: ValueId) -> EggValue {
        let keys = self.keys;
        let support = match ValueRow::read(db, keys, value).map(|r| r.def) {
            Some(Defines::Result(owner)) => {
                OperationRow::read(db, keys, owner.raw()).and_then(|row| row.support)
            }
            _ => None,
        };
        keys.operand
            .encode(db, value, support)
            .expect("operand class")
    }

    fn set_op_operand(&self, op: OpId, index: usize, value: ValueId) {
        let mut db = self.database_mut();
        let op_key = db.find(EggValue::new(op.raw()));
        let slot = db.base(index as i64);
        let class = self.intern_operand_class(&mut db, value);
        db::put_row(&mut db, self.keys.operand_table, 2, &[op_key, slot, class]);
    }

    fn define_value(&self, value: ValueId, definition: Defines, slot: usize) {
        ValueRow::edit(&mut self.database_mut(), self.keys, value, |r| {
            r.def = definition;
            r.slot = slot as i64;
            if !matches!(definition, Defines::Result(_) | Defines::Unbound(_)) {
                r.declared = r.ty;
            }
        });
    }

    pub fn set_origin(&self, location: Option<Span>) -> Option<Span> {
        self.origin.replace(location)
    }

    pub fn create_value(&self, ty: TypeId, defining_op: Option<OpId>) -> Value {
        debug_assert!(
            defining_op.is_none(),
            "create_value defines an unbound value; results are attached by add_operation"
        );
        let id = self.fresh_value();
        ValueRow {
            id,
            ty: i64::from(ty.number()),
            def: Defines::Unbound(id),
            slot: 0,
            declared: -1,
        }
        .write(&mut self.database_mut(), self.keys);
        Value::new(id, ty, None)
    }

    pub(crate) fn create_region(&self) -> RegionId {
        let id = self.fresh_region();
        RegionRow {
            id: id.raw(),
            mode: "cfg".into(),
            owner: None,
            slot: -1,
            entry: None,
        }
        .write(&mut self.database_mut(), self.keys);
        id
    }

    pub(crate) fn create_block(&self, arguments: Vec<Value>) -> BlockId {
        let id = self.fresh_block();
        BlockRow {
            id: id.raw(),
            region: None,
            layout: 0,
        }
        .write(&mut self.database_mut(), self.keys);
        for (slot, value) in arguments.into_iter().enumerate() {
            self.define_value(value.id(), Defines::BlockArgument(id), slot);
        }
        id
    }

    pub(crate) fn add_operation(&self, insertion: InsertionPoint, op: NewOp) -> OpId {
        let id = self.fresh_op();
        OperationRow {
            id: id.raw(),
            kind: op.declaration,
            place: Place::Root,
            position: -1,
            display: -1,
            location: self.origin.get().map_or(-1, |s| i64::from(s.0)),
            support: None,
        }
        .write(&mut self.database_mut(), self.keys);
        for (slot, value) in op.operands.into_iter().enumerate() {
            self.set_op_operand(id, slot, value);
        }
        for (slot, v) in op.results.into_iter().enumerate() {
            self.define_value(v, Defines::Result(id), slot);
        }
        for (slot, r) in op.regions.into_iter().enumerate() {
            RegionRow::edit(&mut self.database_mut(), self.keys, r.raw(), |r| {
                r.owner = Some(id);
                r.slot = slot as i64;
            });
        }
        let owner = self
            .keys
            .attr_owner_op
            .encode(&mut self.database_mut(), id.raw());
        for attr in op.attributes {
            let name = self.terms.symbol_text(attr.name);
            self.set_attribute(owner, &name, attr.value);
        }
        self.insert(insertion, id);
        id
    }

    pub fn insert(&self, insertion: InsertionPoint, op: OpId) {
        match insertion {
            InsertionPoint::Root => self.place(op, Placement::Root),
            InsertionPoint::Region(region) => {
                let position = self.view().graph_op_count(region);
                self.place(op, Placement::Graph(region, position));
            }
            InsertionPoint::Block {
                block,
                mut position,
            } => {
                let mut ops = self.view().block_ops(block);
                if let Some(previous) = ops.iter().position(|&held| held == op) {
                    ops.remove(previous);
                    position -= usize::from(previous < position);
                }
                ops.insert(position, op);
                self.set_block_ops(block, ops);
            }
        }
    }

    fn place(&self, op: OpId, placement: Placement) {
        OperationRow::edit(&mut self.database_mut(), self.keys, op.raw(), |row| {
            let (place, position) = match placement {
                Placement::Root => (Place::Root, -1),
                Placement::Block(block, slot) => (Place::Block(block), slot as i64),
                Placement::Graph(region, display) => {
                    row.display = display as i64;
                    (Place::Graph(region), -1)
                }
            };
            row.place = place;
            row.position = position;
        });
    }

    fn set_block_ops(&self, block: BlockId, ops: Vec<OpId>) {
        for (slot, op) in ops.into_iter().enumerate() {
            self.place(op, Placement::Block(block, slot));
        }
    }

    pub(crate) fn add_block_to_region(&self, region: RegionId, block: BlockId) {
        let slot = self.view().region_blocks(region).len();
        let mut db = self.database_mut();
        let keys = self.keys;
        BlockRow::edit(&mut db, keys, block.raw(), |r| {
            r.region = Some(region);
            r.layout = slot as i64;
        });
        if slot == 0 {
            RegionRow::edit(&mut db, keys, region.raw(), |r| r.entry = Some(block));
        }
    }

    pub(crate) fn set_block_attr(&self, b: BlockId, name: &str, value: AttributeValue) {
        let owner = self
            .keys
            .attr_owner_block
            .encode(&mut self.database_mut(), b.raw());
        self.set_attribute(owner, name, value);
    }

    pub(crate) fn set_op_attr(&self, op: OpId, name: &str, value: AttributeValue) {
        let owner = self
            .keys
            .attr_owner_op
            .encode(&mut self.database_mut(), op.raw());
        self.set_attribute(owner, name, value);
    }

    pub(crate) fn retype_block_argument(&self, block: BlockId, index: usize, ty: TypeId) {
        if let Some(value) = self.view().block_arguments(block).get(index) {
            ValueRow::edit(&mut self.database_mut(), self.keys, value.id(), |r| {
                r.ty = i64::from(ty.number());
                r.declared = r.ty;
            });
        }
    }

    pub(crate) fn append_block_argument(&self, block: BlockId, index: usize, ty: TypeId) -> Value {
        let value = self.create_value(ty, None);
        self.define_value(value.id(), Defines::BlockArgument(block), index);
        value
    }

    pub(crate) fn set_region_nodes(
        &self,
        region: RegionId,
        ports: Vec<Value>,
        ops: Vec<OpId>,
        results: Vec<ValueId>,
    ) {
        RegionRow::edit(&mut self.database_mut(), self.keys, region.raw(), |r| {
            r.mode = "graph".into()
        });
        for (slot, value) in ports.into_iter().enumerate() {
            self.define_value(value.id(), Defines::RegionPort(region), slot);
        }
        self.set_region_results(region, results);
        for op in ops {
            self.insert(InsertionPoint::Region(region), op);
        }
    }

    fn set_region_results(&self, region: RegionId, results: Vec<ValueId>) {
        let mut db = self.database_mut();
        let keys = self.keys;
        let reg_key = db.find(EggValue::new(region.raw()));
        db::erase_indexed(&mut db, keys.yield_table, keys.yield_by_region, &[reg_key]);
        for (slot, value) in results.into_iter().enumerate() {
            let slot_val = db.base(slot as i64);
            let class = self.intern_operand_class(&mut db, value);
            db::put_row(&mut db, keys.yield_table, 2, &[reg_key, slot_val, class]);
        }
    }

    pub(crate) fn append_result(&self, op: OpId, ty: TypeId) -> ValueId {
        let value = self.create_value(ty, None).id();
        self.define_value(value, Defines::Result(op), self.view().op_results(op).len());
        value
    }

    fn normalize_binding(
        &self,
        db: &mut tir_egglog::Database,
        region: RegionId,
        binding: &crate::Binding,
    ) {
        let keys = self.keys;
        let reg_key = db.find(EggValue::new(region.raw()));
        for (role, pairs) in [
            ("entry", binding.ports.clone().zip(binding.operands.clone())),
            ("exit", binding.results.clone().zip(binding.exit.clone())),
            (
                "feedback",
                binding.ports.clone().zip(binding.continue_.clone()),
            ),
        ] {
            let role_val = db.base(role.to_owned());
            for (from, to) in pairs {
                let from_val = db.base(from as i64);
                let to_val = db.base(to as i64);
                db::put_row(
                    db,
                    keys.binding_table,
                    3,
                    &[reg_key, role_val, from_val, to_val],
                );
            }
        }
    }

    pub(crate) fn normalize_op(&self, op: &OpHandle) {
        let id = op.id;
        let regions = op.regions();
        let branch_edges = op
            .clone()
            .as_interface::<dyn crate::BranchTerminator>()
            .map(|branch| branch.successor_operand_slots());
        let gamma = op.clone().as_interface::<dyn crate::Gamma>();
        let theta = op.clone().as_interface::<dyn crate::Theta>();
        let gamma_data = gamma
            .as_ref()
            .map(|g| (g.arms(), g.binding(), g.cases(), g.predicate_slot()));
        let theta_data = theta
            .as_ref()
            .map(|t| (t.body(), t.binding(), t.predicate_slot()));

        let mut db = self.database_mut();
        let keys = self.keys;
        let key = db.find(EggValue::new(id.raw()));
        for (table, index) in [
            (keys.successor_table, keys.successor_by_op),
            (keys.successor_arg_table, keys.successor_arg_by_op),
            (keys.arm_table, keys.arm_by_op),
            (keys.control_table, keys.control_by_op),
        ] {
            db::erase_indexed(&mut db, table, index, &[key]);
        }
        for reg in regions {
            let reg_key = db.find(EggValue::new(reg.raw()));
            db::erase_indexed(
                &mut db,
                keys.binding_table,
                keys.binding_by_region,
                &[reg_key],
            );
        }
        if let Some(edges) = branch_edges {
            for (edge, (block, slots)) in edges.into_iter().enumerate() {
                let edge_val = db.base(edge as i64);
                let dest_val = db.find(EggValue::new(block.raw()));
                db::put_row(&mut db, keys.successor_table, 2, &[key, edge_val, dest_val]);
                for (param, operand) in slots.into_iter().enumerate() {
                    let param_val = db.base(param as i64);
                    let operand_val = db.base(operand as i64);
                    db::put_row(
                        &mut db,
                        keys.successor_arg_table,
                        3,
                        &[key, edge_val, param_val, operand_val],
                    );
                }
            }
        }
        if let Some((arms, binding, cases, _)) = &gamma_data {
            for r in arms {
                self.normalize_binding(&mut db, *r, binding);
            }
            for (case, r) in cases.iter().zip(arms) {
                let is_default = db.base(false);
                let case_val = db.base(case.to_string());
                let arm_val = db.find(EggValue::new(r.raw()));
                db::put_row(
                    &mut db,
                    keys.arm_table,
                    3,
                    &[key, is_default, case_val, arm_val],
                );
            }
            if let Some(r) = arms.last() {
                let is_default = db.base(true);
                let empty = db.base(String::new());
                let arm_val = db.find(EggValue::new(r.raw()));
                db::put_row(
                    &mut db,
                    keys.arm_table,
                    3,
                    &[key, is_default, empty, arm_val],
                );
            }
        }
        if let Some((body, binding, _)) = &theta_data {
            self.normalize_binding(&mut db, *body, binding);
        }
        if gamma_data.is_some() || theta_data.is_some() {
            let gamma_pred = gamma_data.as_ref().map_or(-1_i64, |g| g.3 as i64);
            let theta_body = theta_data.as_ref().map(|t| t.0.raw());
            let theta_pred = theta_data.as_ref().map_or(-1_i64, |t| t.2 as i64);
            let body_reg = keys.opt_region.encode(&mut db, theta_body);
            let row = [
                key,
                db.base(gamma_data.is_some()),
                db.base(gamma_pred),
                db.base(theta_data.is_some()),
                body_reg,
                db.base(theta_pred),
                db.base(if theta_data.is_some() { "true" } else { "none" }.to_owned()),
            ];
            db.insert(keys.control_table, &row).expect("Control row");
        }
    }

    pub(crate) fn bind_forward_values(&self, bindings: &[(ValueId, ValueId)]) {
        if bindings.iter().all(|(old, new)| old == new) {
            return;
        }
        let mut db = self.database_mut();
        let mut program = fixups::Program::load_local(&mut db, &[]).expect("load fixups");
        for &(old, new) in bindings {
            if old != new {
                program
                    .insert_forward_ref((
                        fixups::ValueId::from_raw(old.number()),
                        fixups::ValueId::from_raw(new.number()),
                    ))
                    .expect("insert forward ref");
            }
        }
        program.bind_forward_values().expect("bind forward values");
        program.rebuild().expect("rebuild after forward bind");
    }

    pub(crate) fn resolve_asm_labels(&self, labels: &HashMap<String, BlockId>) {
        if labels.is_empty() {
            return;
        }
        let mut db = self.database_mut();
        let encoded: Vec<(String, i64)> = labels
            .iter()
            .map(|(name, &block)| {
                (
                    name.clone(),
                    attribute_store::encode_id(
                        &db,
                        self.next_id,
                        AttributeValue::Block(block),
                        None,
                    ),
                )
            })
            .collect();
        let mut program = fixups::Program::load_local(&mut db, &[]).expect("load fixups");
        for (name, target) in encoded {
            program
                .insert_asm_label((name, target))
                .expect("insert asm label");
        }
        program.resolve_asm_labels().expect("resolve asm labels");
        program.rebuild().expect("rebuild after asm label resolve");
    }

    pub(crate) fn apply_module_merge(
        &self,
        erase: &[OpId],
        placements: &[(OpId, BlockId, i64)],
        moved_roots: &[OpId],
        type_renames: &[(TypeId, TypeId)],
        attr_renames: &[(OpId, String, AttributeValue)],
    ) {
        if erase.is_empty()
            && placements.is_empty()
            && moved_roots.is_empty()
            && type_renames.is_empty()
            && attr_renames.is_empty()
        {
            return;
        }
        let widths = attr_renames
            .iter()
            .map(|(_, _, value)| attribute_store::opaque_pointer_width(self.terms, value))
            .collect::<Vec<_>>();
        let mut db = self.database_mut();
        let encoded_attrs: Vec<(OpId, String, i64)> = attr_renames
            .iter()
            .zip(widths)
            .map(|((op, name, value), width)| {
                (
                    *op,
                    name.clone(),
                    attribute_store::encode_id(&db, self.next_id, value.clone(), width),
                )
            })
            .collect();
        let mut program = fixups::Program::load_local(&mut db, &[]).expect("load fixups");
        for &op in erase {
            program
                .insert_merge_erase((fixups::OperationId::from_raw(op.number()),))
                .expect("insert merge erase");
        }
        for &(op, block, position) in placements {
            program
                .insert_merge_place((
                    fixups::OperationId::from_raw(op.number()),
                    fixups::BlockId::from_raw(block.number()),
                    position,
                ))
                .expect("insert merge place");
        }
        for &op in moved_roots {
            program
                .insert_merge_moved_root((fixups::OperationId::from_raw(op.number()),))
                .expect("insert merge moved root");
        }
        for &(old, new) in type_renames {
            let new_raw = i64::from(new.number());
            program
                .insert_merge_type_rename((i64::from(old.number()), new_raw, new_raw))
                .expect("insert merge type rename");
        }
        for (op, name, handle) in encoded_attrs {
            program
                .insert_merge_attr_rename((
                    fixups::OperationId::from_raw(op.number()),
                    name,
                    handle,
                ))
                .expect("insert merge attr rename");
        }
        program.merge_modules().expect("merge modules");
        program.rebuild().expect("rebuild after module merge");
    }
}
