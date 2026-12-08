//! Context-owned type terms, symbols and constructor declarations.

mod tables;

pub use tables::TermCtors;

use graphlog_core::ops::table as table_ops;
use graphlog_core::{Table, TableBuilder};
use std::{cell::RefCell, fmt, rc::Rc};
use tables::{Declaration, TermCache};

use std::sync::{
    Arc,
    atomic::{AtomicU32, Ordering},
};

use smallvec::SmallVec;
use tir_adt::Sym;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypeId(u32);

impl TypeId {
    /// `builtin.state<memory>`, the first term the store interns, so a memory
    /// state is told from a value without a lookup.
    pub const STATE: TypeId = TypeId(0);
    pub const FP_ENV: TypeId = TypeId(1);

    pub fn number(self) -> u32 {
        self.0
    }

    pub fn from_number(n: u32) -> Self {
        Self(n)
    }

    pub fn as_index(self) -> usize {
        self.0 as usize
    }
}

impl From<u32> for TypeId {
    fn from(value: u32) -> Self {
        Self(value)
    }
}

impl fmt::Debug for TypeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TypeId({})", self.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct CtorId(u32);

impl CtorId {
    pub fn number(self) -> u32 {
        self.0
    }
}

/// A name a term argument holds: a definition, a resource, a register class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Name(u32);

impl Name {
    /// The symbol's position in this context.
    pub fn number(self) -> u32 {
        self.0
    }

    /// Recover a symbol handle from its context-local number.
    pub fn from_number(number: u32) -> Self {
        Self(number)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeArg {
    /// A width, a length, a field offset.
    Nat(u64),
    /// A definition name, a resource, a register class.
    Sym(Name),
    /// A child type, by id: equality never expands a child.
    Type(TypeId),
    /// A variable: a de Bruijn index under a [`TypeArg::Lam`], or a variable
    /// of inference. An IR value never has a type with a free variable.
    Var(u32),
    /// A binder with its arity: generic definitions, signature schemes.
    Lam(u32, Box<TypeArg>),
    List(Box<[TypeArg]>),
}

impl TypeArg {
    /// The child type, when the argument is one.
    pub fn as_type(&self) -> Option<TypeId> {
        match self {
            TypeArg::Type(id) => Some(*id),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(i64)]
pub enum Kind {
    Data,
    /// State dependencies order effects and carry no value.
    Ghost,
    Nat,
    Sym,
    /// A flag: `Nat(0)` or `Nat(1)`.
    Bool,
}

impl Kind {
    fn from_number(n: i64) -> Self {
        [Self::Data, Self::Ghost, Self::Nat, Self::Sym, Self::Bool][n as usize]
    }
}

/// The shape of one constructor parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Param {
    One(Kind),
    /// Present or absent. Only the last parameter can be optional.
    Opt(Kind),
    List(Kind),
    /// A list of `(name, type)` pairs, each a two-element list.
    Fields,
    /// An index whose kind is the named source domain.
    Source(&'static str),
    /// A list whose elements have a source-defined shape.
    ListOf(&'static Param),
    /// An omitted trailing source argument, encoded without an Option tag.
    Optional(&'static Param),
    /// An untagged source sum, encoded as one of its payloads.
    Encoded(&'static str, &'static [Param]),
    /// Not checked by shape: the constructor's `validate` checks it.
    Any,
}

#[derive(Debug)]
pub struct TypeCtor {
    pub dialect: &'static str,
    /// `"i"`, `"f"`, `"p"`, `"named"`, …
    pub name: &'static str,
    pub params: &'static [(&'static str, Param)],
    pub kind: Kind,
    /// Checks what the shapes in `params` do not.
    pub validate: fn(&Terms, &[TypeArg]) -> Result<(), String>,
    /// The width of the bit vector a value of the type is, or `None` for a
    /// type that is not one bit vector.
    pub carrier: fn(&Terms, &[TypeArg]) -> Option<TypeArg>,
}

pub fn valid(_: &Terms, _: &[TypeArg]) -> Result<(), String> {
    Ok(())
}

pub fn no_carrier(_: &Terms, _: &[TypeArg]) -> Option<TypeArg> {
    None
}

fn first_arg(_: &Terms, args: &[TypeArg]) -> Option<TypeArg> {
    args.first().cloned()
}

fn float_carrier(terms: &Terms, args: &[TypeArg]) -> Option<TypeArg> {
    let [exponent, mantissa] = args else {
        return None;
    };
    let fraction = terms.nat_add(mantissa.clone(), TypeArg::Nat(1));
    Some(terms.nat_add(exponent.clone(), fraction))
}

/// The constructors the semantic layer reads, registered first and in this
/// order, so their ids are constants.
pub mod ctor {
    use super::{
        CtorId, Kind, Param, TypeArg, TypeCtor, first_arg, float_carrier, no_carrier, valid,
    };

    /// `builtin.i<W>`: a bit vector of `W` bits, any width.
    pub const INT: CtorId = CtorId(0);
    /// `builtin.f<E, M>`: a binary float with `E` exponent and `M` stored
    /// mantissa bits; its carrier is `i<E+M+1>`.
    pub const FLOAT: CtorId = CtorId(1);
    pub const UNIT: CtorId = CtorId(2);
    pub const TUPLE: CtorId = CtorId(3);
    /// `builtin.state<R>`: an ordering dependency on resource `R`.
    pub const STATE: CtorId = CtorId(4);
    /// `nat.add<[W]>`: a sum of widths in normal form.
    pub const NAT_ADD: CtorId = CtorId(5);
    /// `sem.raw<W>`: `W` bits with no arithmetic reading yet; a float carrier.
    pub const RAW: CtorId = CtorId(6);
    /// `sem.iter<T>`: a sequence of `T` a semantic loop walks.
    pub const ITER: CtorId = CtorId(7);
    /// `sem.state`: the state of a semantic description, any resource.
    pub const SEM_STATE: CtorId = CtorId(8);
    /// `type.named<N, [A]>`: the type a `type.def !N` declares, applied to
    /// `A`. Its kind is its definition's; see [`super::Terms::define`].
    pub const NAMED: CtorId = CtorId(9);

    pub(super) const BASE: [TypeCtor; 10] = [
        TypeCtor {
            dialect: "builtin",
            name: "i",
            params: &[("width", Param::One(Kind::Nat))],
            kind: Kind::Data,
            validate: valid,
            carrier: first_arg,
        },
        TypeCtor {
            dialect: "builtin",
            name: "f",
            params: &[
                ("exponent", Param::One(Kind::Nat)),
                ("mantissa", Param::One(Kind::Nat)),
            ],
            kind: Kind::Data,
            validate: valid,
            carrier: float_carrier,
        },
        TypeCtor {
            dialect: "builtin",
            name: "unit",
            params: &[],
            kind: Kind::Data,
            validate: valid,
            carrier: no_carrier,
        },
        TypeCtor {
            dialect: "builtin",
            name: "tuple",
            params: &[("elements", Param::List(Kind::Data))],
            kind: Kind::Data,
            validate: valid,
            carrier: no_carrier,
        },
        TypeCtor {
            dialect: "builtin",
            name: "state",
            params: &[("resource", Param::One(Kind::Sym))],
            kind: Kind::Ghost,
            validate: valid,
            carrier: no_carrier,
        },
        TypeCtor {
            dialect: "nat",
            name: "add",
            params: &[("terms", Param::List(Kind::Nat))],
            kind: Kind::Nat,
            validate: valid,
            carrier: no_carrier,
        },
        TypeCtor {
            dialect: "sem",
            name: "raw",
            params: &[("width", Param::One(Kind::Nat))],
            kind: Kind::Data,
            validate: valid,
            carrier: first_arg,
        },
        TypeCtor {
            dialect: "sem",
            name: "iter",
            params: &[("element", Param::One(Kind::Data))],
            kind: Kind::Data,
            validate: valid,
            carrier: no_carrier,
        },
        TypeCtor {
            dialect: "sem",
            name: "state",
            params: &[],
            kind: Kind::Ghost,
            validate: valid,
            carrier: no_carrier,
        },
        TypeCtor {
            dialect: "type",
            name: "named",
            params: &[("name", Param::One(Kind::Sym)), ("args", Param::Any)],
            kind: Kind::Data,
            validate: |_, args| match args.get(1) {
                Some(TypeArg::List(_)) => Ok(()),
                _ => Err("type 'type.named' takes a list of arguments".to_string()),
            },
            carrier: no_carrier,
        },
    ];
}

/// A term read back from the store.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeTerm {
    ctor: CtorId,
    args: Arc<[TypeArg]>,
}

impl TypeTerm {
    pub fn ctor(&self) -> CtorId {
        self.ctor
    }

    pub fn args(&self) -> &[TypeArg] {
        &self.args
    }
}

/// The arguments of one term.
pub type Args = SmallVec<[TypeArg; 4]>;

/// The integer widths every store interns up front.
pub const FIXED_INT_WIDTHS: u64 = 128;

/// Context-local type handles are positions in insertion order.
pub struct Terms {
    table: Rc<RefCell<Table>>,
    ctors: TermCtors,
    cache: RefCell<TermCache>,
    next_entity: Arc<AtomicU32>,
}

impl AsRef<Terms> for Terms {
    fn as_ref(&self) -> &Terms {
        self
    }
}

impl Default for Terms {
    fn default() -> Self {
        Self::new()
    }
}

impl Terms {
    pub fn new() -> Self {
        Self::with_entity_ids(Arc::default())
    }

    /// Allocate type names from the context's shared entity sequence.
    pub fn with_entity_ids(next_entity: Arc<AtomicU32>) -> Self {
        let mut builder = TableBuilder::new("Terms");
        let ctors = TermCtors::register(&mut builder);
        let table = Rc::new(RefCell::new(builder.build()));
        Self::with_table(table, ctors, next_entity)
    }

    /// Share the type and symbol partitions inside the context's [`Table`].
    pub fn with_table(
        table: Rc<RefCell<Table>>,
        ctors: TermCtors,
        next_entity: Arc<AtomicU32>,
    ) -> Self {
        let terms = Self {
            table,
            ctors,
            cache: RefCell::new(TermCache::default()),
            next_entity,
        };
        for ctor in &ctor::BASE {
            terms.register(ctor);
        }
        for resource in ["memory", "fp.env"] {
            let resource = TypeArg::Sym(terms.name(resource));
            terms
                .intern(ctor::STATE, vec![resource])
                .expect("a state type");
        }
        terms
    }

    /// Returns the fixed [`TermCtors`] handles registered in the backing table.
    pub fn term_ctors(&self) -> TermCtors {
        self.ctors
    }

    /// Register a constructor under its qualified name.
    pub fn register(&self, ctor: &'static TypeCtor) -> CtorId {
        let mut cache = self.cache.borrow_mut();
        if let Some(&id) = cache.ctors_by_name.get(&(ctor.dialect, ctor.name)) {
            let decl = &mut cache.declarations[id.0 as usize];
            if decl.info.params != ctor.params && !decl.additional.contains(&ctor.params) {
                decl.additional.push(ctor.params);
            }
            return id;
        }
        let id = CtorId(cache.declarations.len() as u32);
        cache.ctors_by_name.insert((ctor.dialect, ctor.name), id);
        cache.declarations.push(Declaration {
            info: ctor,
            additional: Vec::new(),
            variadic_tail: false,
        });
        let default_slot = match ctor.params.last() {
            Some((_, Param::Opt(_) | Param::Optional(_))) => ctor.params.len() as i64 - 1,
            _ => -1,
        };
        let mut table = self.table.borrow_mut();
        let empty = table.intern_node_list(Vec::new());
        self.ctors
            .write_ctor_row(&mut table, id, ctor, default_slot, empty);
        id
    }

    pub fn ctor_named(&self, dialect: &str, name: &str) -> Option<CtorId> {
        let cache = self.cache.borrow();
        cache.declarations.iter().enumerate().find_map(|(idx, d)| {
            (d.info.dialect == dialect && d.info.name == name).then_some(CtorId(idx as u32))
        })
    }

    pub fn ctor_info(&self, ctor: CtorId) -> &'static TypeCtor {
        self.cache.borrow().declarations[ctor.0 as usize].info
    }

    /// Mark a constructor as the open tail of a function parameter list.
    pub fn mark_variadic_tail(&self, ctor: CtorId) {
        self.cache.borrow_mut().declarations[ctor.0 as usize].variadic_tail = true;
    }

    /// Whether this type denotes an open function parameter tail.
    pub fn is_variadic_tail(&self, ty: TypeId) -> bool {
        let cache = self.cache.borrow();
        let ctor = cache.term_rows[ty.0 as usize].0;
        cache.declarations[ctor.0 as usize].variadic_tail
    }

    /// Every constructor registered so far, in registration order.
    pub fn ctors(&self) -> Vec<CtorId> {
        (0..self.cache.borrow().declarations.len() as u32)
            .map(CtorId)
            .collect()
    }

    /// Intern a spelling for use in this context.
    pub fn intern_symbol(&self, text: &str) -> Sym {
        let mut cache = self.cache.borrow_mut();
        if let Some(&sym) = cache.sym_by_text.get(text) {
            return sym;
        }
        let id = Sym::from_number(cache.sym_texts.len() as u32);
        cache.sym_texts.push(text.to_owned());
        cache.sym_by_text.insert(text.to_owned(), id);
        let mut table = self.table.borrow_mut();
        self.ctors
            .write_symbol_row(&mut table, id, text, -1, Kind::Data);
        id
    }

    /// Find a spelling already interned in this context.
    pub fn symbol_lookup(&self, text: &str) -> Option<Sym> {
        self.cache.borrow().sym_by_text.get(text).copied()
    }

    /// Read a spelling by its symbol handle.
    pub fn symbol_text(&self, symbol: Sym) -> String {
        self.symbol_at(symbol.index()).expect("interned symbol")
    }

    /// Borrow a spelling by its symbol handle without allocating a `String`.
    pub fn with_symbol_text<R>(&self, symbol: Sym, f: impl FnOnce(&str) -> R) -> R {
        let cache = self.cache.borrow();
        let text = cache
            .sym_texts
            .get(symbol.index())
            .expect("interned symbol");
        f(text.as_str())
    }

    /// Borrow two spellings by their symbol handles without allocating.
    pub fn with_symbol_texts_2<R>(&self, a: Sym, b: Sym, f: impl FnOnce(&str, &str) -> R) -> R {
        let cache = self.cache.borrow();
        let sa = cache.sym_texts.get(a.index()).expect("interned symbol");
        let sb = cache.sym_texts.get(b.index()).expect("interned symbol");
        f(sa.as_str(), sb.as_str())
    }

    /// Compare a symbol's spelling against `expected` without allocating.
    pub fn symbol_eq(&self, symbol: Sym, expected: &str) -> bool {
        let cache = self.cache.borrow();
        cache
            .sym_texts
            .get(symbol.index())
            .is_some_and(|s| s == expected)
    }

    /// Read a spelling by its position in this context.
    pub fn symbol_at(&self, index: usize) -> Option<String> {
        self.cache.borrow().sym_texts.get(index).cloned()
    }

    pub fn name(&self, text: &str) -> Name {
        let sym = self.intern_symbol(text);
        let mut table = self.table.borrow_mut();
        let row = table_ops::lookup(&table, self.ctors.symbol, &[sym.index() as u32])
            .expect("symbol lookup")
            .expect("interned symbol");
        let part = table.partition(self.ctors.symbol).expect("symbol part");
        let entity_id = part.payload(row, 1);
        let entity = table.resolve_int(entity_id).expect("entity int");
        if entity >= 0 {
            return Name(entity as u32);
        }
        let kind = Kind::from_number(i64::from(part.payload(row, 2)));
        let id = self.next_entity.fetch_add(1, Ordering::Relaxed);
        self.ctors
            .write_symbol_row(&mut table, sym, text, i64::from(id), kind);
        let name = Name(id);
        self.cache.borrow_mut().sym_by_entity.insert(name, sym);
        name
    }

    pub fn name_text(&self, name: Name) -> String {
        let sym = self
            .cache
            .borrow()
            .sym_by_entity
            .get(&name)
            .copied()
            .expect("interned type name");
        self.symbol_text(sym)
    }

    /// Intern `ctor` applied to `args`; see [`Terms::try_intern`].
    pub fn intern(&self, ctor: CtorId, args: Vec<TypeArg>) -> Result<TypeId, String> {
        self.try_intern(ctor, args.into_boxed_slice())
    }

    /// Check `ctor` applied to `args` and intern it in normal form.
    pub fn try_intern(&self, ctor: CtorId, args: Box<[TypeArg]>) -> Result<TypeId, String> {
        if args.is_empty()
            && let Some(&id) = self.cache.borrow().nullary_by_ctor.get(&ctor)
        {
            return Ok(id);
        }
        let args = self.normal_form(ctor, args);
        if let Some(args) = self.without_default(ctor, &args) {
            return self.try_intern(ctor, args);
        }
        self.check(ctor, &args)?;
        let id = self.intern_application(ctor, &args);
        if args.is_empty() {
            self.cache.borrow_mut().nullary_by_ctor.insert(ctor, id);
        }
        Ok(id)
    }

    /// Intern a partial constructor used only as a type pattern.
    pub fn intern_pattern(&self, ctor: CtorId, args: Vec<TypeArg>) -> Result<TypeId, String> {
        if args.len() > self.ctor_info(ctor).params.len() {
            return Err("type pattern has too many arguments".into());
        }
        Ok(self.intern_application(ctor, &args))
    }

    fn intern_application(&self, ctor: CtorId, args: &[TypeArg]) -> TypeId {
        let mut table = self.table.borrow_mut();
        let mut cache = self.cache.borrow_mut();
        let arguments = self.ctors.encode_list(&mut table, &mut cache, args);
        if let Ok(Some(row)) = table_ops::lookup(&table, self.ctors.type_term, &[ctor.0, arguments])
        {
            let id = table
                .partition(self.ctors.type_term)
                .expect("TypeTerm part")
                .output(row)
                .expect("TypeTerm out");
            return TypeId(id);
        }
        let id = cache.term_rows.len() as u32;
        table_ops::insert(
            &mut table,
            self.ctors.type_term,
            &[ctor.0, arguments],
            Some(id),
            &[],
        )
        .expect("TypeTerm insert");
        cache.term_rows.push((ctor, arguments));
        TypeId(id)
    }

    /// Let the optional last argument of `ctor` default to `value`. A term
    /// that spells the default out interns as the one that omits it.
    pub fn set_default(&self, ctor: CtorId, value: TypeArg) -> Result<(), String> {
        let (slot, previous) = self.ctor_default(ctor);
        if let Some(previous) = previous {
            if previous == value {
                return Ok(());
            }
            let name = self.ctor_info(ctor).name;
            return Err(format!(
                "type '{name}' already defaults to {}",
                self.display_arg(&previous)
            ));
        }
        let info = self.ctor_info(ctor);
        let mut table = self.table.borrow_mut();
        let mut cache = self.cache.borrow_mut();
        let list = self.ctors.encode_list(&mut table, &mut cache, &[value]);
        self.ctors
            .write_ctor_row(&mut table, ctor, info, slot, list);
        Ok(())
    }

    fn ctor_default(&self, ctor: CtorId) -> (i64, Option<TypeArg>) {
        let table = self.table.borrow();
        let cache = self.cache.borrow();
        let row = table_ops::lookup(&table, self.ctors.type_ctor, &[ctor.0])
            .expect("TypeCtor lookup")
            .expect("registered TypeCtor");
        let part = table.partition(self.ctors.type_ctor).expect("TypeCtor");
        let slot = table
            .resolve_int(part.payload(row, 3))
            .expect("default slot");
        let list = part.payload(row, 4);
        let arg = self.ctors.decode_arg_at(&table, &cache, list, 0);
        (slot, arg)
    }

    fn without_default(&self, ctor: CtorId, args: &[TypeArg]) -> Option<Box<[TypeArg]>> {
        let (last, rest) = args.split_last()?;
        let (slot, default) = self.ctor_default(ctor);
        (slot == rest.len() as i64 && default.as_ref() == Some(last)).then(|| rest.into())
    }

    fn check(&self, ctor: CtorId, args: &[TypeArg]) -> Result<(), String> {
        let info = self.ctor_info(ctor);
        let fixed = info
            .params
            .iter()
            .filter(|(_, p)| !matches!(p, Param::Opt(_) | Param::Optional(_)));
        let arity_ok = args.len() == info.params.len() || args.len() == fixed.count();
        if !arity_ok {
            return Err(format!(
                "type '{}.{}' takes {} arguments, got {}",
                info.dialect,
                info.name,
                info.params.len(),
                args.len()
            ));
        }
        for ((param, shape), arg) in info.params.iter().zip(args) {
            if !self.fits_param(shape, arg) {
                return Err(format!(
                    "type '{}.{}' parameter '{param}' does not take {}",
                    info.dialect,
                    info.name,
                    self.display_arg(arg)
                ));
            }
        }
        (info.validate)(self, args)
    }

    /// Check one argument against its declared parameter shape.
    pub fn fits_param(&self, shape: &Param, arg: &TypeArg) -> bool {
        self.matches_param(shape, arg, &mut Vec::new())
    }

    fn matches_param<'a>(
        &self,
        shape: &Param,
        arg: &'a TypeArg,
        visiting: &mut Vec<(&'static str, &'a TypeArg)>,
    ) -> bool {
        if matches!(arg, TypeArg::Var(_)) {
            return true;
        }
        match (shape, arg) {
            (Param::One(kind) | Param::Opt(kind), arg) => self.fits(*kind, arg),
            (Param::List(kind), TypeArg::List(items)) => {
                items.iter().all(|item| self.fits(*kind, item))
            }
            (Param::Fields, TypeArg::List(fields)) => fields.iter().all(|field| {
                let TypeArg::List(pair) = field else {
                    return false;
                };
                let [name, ty] = pair.as_ref() else {
                    return false;
                };
                self.fits(Kind::Sym, name)
                    && self.matches_param(&Param::Source("std::ir::Ty"), ty, visiting)
            }),
            (Param::Source(domain) | Param::Encoded(domain, _), arg) => {
                if self.fits_builtin_source(domain, arg) {
                    return true;
                }
                if visiting.contains(&(domain, arg)) {
                    return false;
                }
                visiting.push((domain, arg));
                let registered = self.cache.borrow().declarations.clone();
                let declared = match shape {
                    Param::Encoded(_, alternatives) => *alternatives,
                    _ => &[],
                };
                let valid = declared
                    .iter()
                    .any(|param| self.matches_param(param, arg, visiting))
                    || registered.into_iter().any(|decl| {
                        std::iter::once(decl.info.params)
                            .chain(decl.additional)
                            .flatten()
                            .any(|(_, param)| {
                                has_encoding(param, domain, &mut |alt| {
                                    self.matches_param(alt, arg, visiting)
                                })
                            })
                    });
                visiting.pop();
                valid
            }
            (Param::Optional(element), arg) => self.matches_param(element, arg, visiting),
            (Param::ListOf(element), TypeArg::List(items)) => items
                .iter()
                .all(|item| self.matches_param(element, item, visiting)),
            (Param::Any, _) => true,
            _ => false,
        }
    }

    fn fits_builtin_source(&self, domain: &str, arg: &TypeArg) -> bool {
        match arg {
            TypeArg::Type(ty) => {
                domain == "std::ir::Ty" && matches!(self.kind(*ty), Kind::Data | Kind::Ghost)
            }
            TypeArg::Sym(name) => {
                let spelling = self.name_text(*name);
                matches!(
                    (domain, spelling.as_str()),
                    ("String", _)
                        | ("std::ir::EffectSet", "std::ir::Pure")
                        | ("std::ir::RegionKind", "std::ir::Cfg" | "std::ir::Nodes")
                        | ("std::ir::Resource", "memory")
                )
            }
            _ => false,
        }
    }

    fn fits(&self, kind: Kind, arg: &TypeArg) -> bool {
        match (kind, arg) {
            (_, TypeArg::Var(_)) => true,
            (Kind::Nat, TypeArg::Nat(_)) | (Kind::Sym, TypeArg::Sym(_)) => true,
            (Kind::Bool, TypeArg::Nat(flag)) => *flag <= 1,
            (kind, TypeArg::Type(id)) => self.kind(*id) == kind,
            _ => false,
        }
    }

    fn normal_form(&self, ctor: CtorId, args: Box<[TypeArg]>) -> Box<[TypeArg]> {
        if ctor != ctor::NAT_ADD {
            return args;
        }
        let [TypeArg::List(items)] = &*args else {
            return args;
        };
        let (constant, mut parts) = self.flatten_sum(items);
        parts.sort_by_key(sum_order);
        if constant != 0 {
            parts.push(TypeArg::Nat(constant));
        }
        Box::new([TypeArg::List(parts.into())])
    }

    fn flatten_sum(&self, items: &[TypeArg]) -> (u64, Vec<TypeArg>) {
        let mut constant = 0u64;
        let mut parts = Vec::new();
        for item in items {
            match item {
                TypeArg::Nat(n) => constant += n,
                TypeArg::Type(id) if self.ctor(*id) == ctor::NAT_ADD => {
                    let [TypeArg::List(inner)] = &*self.term(*id).args else {
                        unreachable!("a sum holds one list")
                    };
                    let (more, rest) = self.flatten_sum(inner);
                    constant += more;
                    parts.extend(rest);
                }
                other => parts.push(other.clone()),
            }
        }
        (constant, parts)
    }

    /// The width `a + b`: a constant when both are, else a sum term.
    pub fn nat_add(&self, a: TypeArg, b: TypeArg) -> TypeArg {
        let (constant, mut parts) = self.flatten_sum(&[a, b]);
        if parts.is_empty() {
            return TypeArg::Nat(constant);
        }
        if constant == 0 && parts.len() == 1 {
            return parts.pop().unwrap();
        }
        parts.push(TypeArg::Nat(constant));
        let id = self
            .intern(ctor::NAT_ADD, vec![TypeArg::List(parts.into())])
            .expect("a sum of widths");
        TypeArg::Type(id)
    }

    pub fn ctor(&self, id: TypeId) -> CtorId {
        self.cache.borrow().term_rows[id.0 as usize].0
    }

    pub fn kind(&self, id: TypeId) -> Kind {
        let ctor = self.ctor(id);
        if ctor == ctor::NAMED
            && let Some(TypeArg::Sym(name)) = self.arg(id, 0)
            && let Some(&sym) = self.cache.borrow().sym_by_entity.get(&name)
        {
            let table = self.table.borrow();
            if let Ok(Some(row)) =
                table_ops::lookup(&table, self.ctors.symbol, &[sym.index() as u32])
            {
                let raw = table
                    .partition(self.ctors.symbol)
                    .expect("Symbol part")
                    .payload(row, 2);
                return Kind::from_number(i64::from(raw));
            }
        }
        self.ctor_info(ctor).kind
    }

    /// Record the kind of the most recent definition of `name`.
    pub fn define(&self, name: Name, kind: Kind) {
        let sym = self
            .cache
            .borrow()
            .sym_by_entity
            .get(&name)
            .copied()
            .expect("interned type name");
        let text = self.symbol_text(sym);
        let mut table = self.table.borrow_mut();
        self.ctors
            .write_symbol_row(&mut table, sym, &text, i64::from(name.0), kind);
    }

    /// Whether this ID has an application and a registered constructor.
    pub fn has_type(&self, id: TypeId) -> bool {
        let cache = self.cache.borrow();
        cache
            .term_rows
            .get(id.0 as usize)
            .is_some_and(|&(ctor, _)| (ctor.0 as usize) < cache.declarations.len())
    }

    pub fn term(&self, id: TypeId) -> TypeTerm {
        let table = self.table.borrow();
        let cache = self.cache.borrow();
        let (ctor, list_id) = cache.term_rows[id.0 as usize];
        TypeTerm {
            ctor,
            args: self.ctors.decode_list(&table, &cache, list_id).into(),
        }
    }

    /// The arguments of `id`.
    pub fn args(&self, id: TypeId) -> Args {
        self.term(id).args.iter().cloned().collect()
    }

    /// Argument `index` of `id`, read without cloning the others.
    pub fn arg(&self, id: TypeId, index: usize) -> Option<TypeArg> {
        let table = self.table.borrow();
        let cache = self.cache.borrow();
        let (_, list_id) = *cache.term_rows.get(id.0 as usize)?;
        self.ctors.decode_arg_at(&table, &cache, list_id, index)
    }

    /// Argument `index` of `id` when it is a constant [`TypeArg::Nat`].
    pub fn nat(&self, id: TypeId, index: usize) -> Option<u64> {
        match self.arg(id, index)? {
            TypeArg::Nat(n) => Some(n),
            _ => None,
        }
    }

    /// Argument `index` of `id` when it is a child type.
    pub fn child(&self, id: TypeId, index: usize) -> Option<TypeId> {
        self.arg(id, index)?.as_type()
    }

    /// The width of `builtin.i<W>` when `W` is a constant.
    pub fn int_width(&self, id: TypeId) -> Option<u64> {
        (self.ctor(id) == ctor::INT).then(|| self.nat(id, 0))?
    }

    /// The carrier width of `id`; see [`TypeCtor::carrier`].
    pub fn carrier(&self, id: TypeId) -> Option<TypeArg> {
        let term = self.term(id);
        (self.ctor_info(term.ctor).carrier)(self, &term.args)
    }

    /// The carrier width of `id` when it is a constant.
    pub fn bit_width(&self, id: TypeId) -> Option<u64> {
        match self.carrier(id)? {
            TypeArg::Nat(width) => Some(width),
            _ => None,
        }
    }

    /// `builtin.i<width>`.
    pub fn int(&self, width: u64) -> TypeId {
        if let Ok(w) = usize::try_from(width)
            && w < 129
        {
            if let Some(id) = self.cache.borrow().ints[w] {
                return id;
            }
            let id = self
                .intern(ctor::INT, vec![TypeArg::Nat(width)])
                .expect("an integer type");
            self.cache.borrow_mut().ints[w] = Some(id);
            return id;
        }
        self.intern(ctor::INT, vec![TypeArg::Nat(width)])
            .expect("an integer type")
    }

    /// `builtin.f<exponent, mantissa>`.
    pub fn float(&self, exponent: u64, mantissa: u64) -> TypeId {
        if exponent == 8 && mantissa == 23 {
            if let Some(id) = self.cache.borrow().f32_ty {
                return id;
            }
            let id = self
                .intern(ctor::FLOAT, vec![TypeArg::Nat(8), TypeArg::Nat(23)])
                .expect("a float type");
            self.cache.borrow_mut().f32_ty = Some(id);
            return id;
        }
        if exponent == 11 && mantissa == 52 {
            if let Some(id) = self.cache.borrow().f64_ty {
                return id;
            }
            let id = self
                .intern(ctor::FLOAT, vec![TypeArg::Nat(11), TypeArg::Nat(52)])
                .expect("a float type");
            self.cache.borrow_mut().f64_ty = Some(id);
            return id;
        }
        let args = vec![TypeArg::Nat(exponent), TypeArg::Nat(mantissa)];
        self.intern(ctor::FLOAT, args).expect("a float type")
    }

    /// The exponent and mantissa widths of `builtin.f<E, M>` when both are
    /// constants.
    pub fn float_format(&self, id: TypeId) -> Option<(u64, u64)> {
        if self.ctor(id) != ctor::FLOAT {
            return None;
        }
        Some((self.nat(id, 0)?, self.nat(id, 1)?))
    }

    /// Ids published so far: every id below it names a row a reader loads.
    pub fn len(&self) -> u32 {
        self.cache.borrow().term_rows.len() as u32
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// `id` in the generic spelling `!dialect.name<args>`.
    pub fn display(&self, id: TypeId) -> String {
        let term = self.term(id);
        let info = self.ctor_info(term.ctor);
        let mut out = format!("!{}.{}", info.dialect, info.name);
        if !term.args.is_empty() {
            let args: Vec<_> = term.args.iter().map(|arg| self.display_arg(arg)).collect();
            out += &format!("<{}>", args.join(", "));
        }
        out
    }

    pub fn display_arg(&self, arg: &TypeArg) -> String {
        match arg {
            TypeArg::Nat(n) => n.to_string(),
            TypeArg::Sym(name) => self.name_text(*name),
            TypeArg::Type(id) => self.display(*id),
            TypeArg::Var(index) => format!("${index}"),
            TypeArg::Lam(arity, body) => format!("\\{arity}. {}", self.display_arg(body)),
            TypeArg::List(items) => {
                let items: Vec<_> = items.iter().map(|item| self.display_arg(item)).collect();
                format!("[{}]", items.join(", "))
            }
        }
    }
}

// Summands sort by variable, then by term id, so equal sums have one order.
fn sum_order(arg: &TypeArg) -> (u8, u32) {
    match arg {
        TypeArg::Var(index) => (0, *index),
        TypeArg::Type(id) => (1, id.0),
        _ => (2, 0),
    }
}

fn has_encoding(shape: &Param, domain: &str, accepts: &mut impl FnMut(&Param) -> bool) -> bool {
    match shape {
        Param::Encoded(source, alternatives) => {
            (*source == domain && alternatives.iter().any(&mut *accepts))
                || alternatives
                    .iter()
                    .any(|alt| has_encoding(alt, domain, accepts))
        }
        Param::ListOf(element) | Param::Optional(element) => has_encoding(element, domain, accepts),
        _ => false,
    }
}

/// Read an interned type term directly from a Graphlog [`Table`].
pub fn type_term_in_table(table: &Table, ctors: &TermCtors, ty: TypeId) -> Option<TypeTerm> {
    let part = table.partition(ctors.type_term).ok()?;
    let row = part
        .live_rows()
        .find(|&r| part.output(r) == Some(ty.number()))?;
    let ctor = CtorId(part.key(row, 0));
    let list_id = part.key(row, 1);
    let elems = table.resolve_node_list(list_id)?;
    let args: Option<Vec<TypeArg>> = elems
        .iter()
        .map(|&n| tables::decode_arg_from_table(table, ctors, n))
        .collect();
    Some(TypeTerm {
        ctor,
        args: args?.into(),
    })
}

/// Resolve a registered type constructor directly from a Graphlog [`Table`].
pub fn type_ctor_in_table(
    table: &Table,
    ctors: &TermCtors,
    dialect: &str,
    name: &str,
) -> Option<CtorId> {
    let part = table.partition(ctors.type_ctor).ok()?;
    for row in part.live_rows() {
        let d = table.resolve_string(part.payload(row, 0))?;
        let n = table.resolve_string(part.payload(row, 1))?;
        if d == dialect && n == name {
            return Some(CtorId(part.key(row, 0)));
        }
    }
    None
}
