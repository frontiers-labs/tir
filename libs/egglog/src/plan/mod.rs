// The query planner of oatlog (thesis §3.3-3.4): typed rules become the
// rule trie of each ruleset, decided from the schema alone.

pub(crate) mod hir;
mod order;
pub(crate) mod permute;
mod seminaive;
mod trie;

use std::cell::RefCell;
use std::collections::HashSet;

use tir_adt::FxBuildHasher;

use hir::{Rule, Var, hoist, simplify};
use permute::{Symmetries, extract_symmetries};

use crate::ast::Literal;
use crate::vm::{
    ConstDecl, ExternDecl, GroupDecl, IndexDecl, ProgramFile, RulesetDecl, SortClass, SortDecl,
    TableDecl, map_merge,
};
use crate::{Error, ExternId, Merge, Schema, SortId, SortKind, TableId, Value, sort};

// The rules of one ruleset, or of a part of one. A query keeps the rules
// that have no actions, so their matches can be counted; a combined
// ruleset has no rules and names its members; the rules of a `once` part
// read no table, so they match on the first run only; those of a `colored`
// one match in the colors only.
pub(crate) struct Source<'a> {
    pub(crate) name: &'a str,
    pub(crate) relaxed: bool,
    pub(crate) query: bool,
    pub(crate) once: bool,
    pub(crate) colored: bool,
    pub(crate) rules: Vec<&'a Rule>,
    pub(crate) members: &'a [String],
}

// The tables, primitives and indexes a program refers to, by their
// position in the program file.
#[derive(Default)]
pub(crate) struct Symbols {
    pub(crate) tables: Vec<TableId>,
    pub(crate) externs: Vec<ExternId>,
    pub(crate) indexes: Vec<IndexDecl>,
}

impl Symbols {
    pub(crate) fn table(&mut self, table: TableId) -> u32 {
        position(&mut self.tables, table)
    }

    pub(crate) fn prim(&mut self, prim: ExternId) -> u32 {
        position(&mut self.externs, prim)
    }

    pub(crate) fn index(&mut self, table: TableId, order: Vec<usize>) -> u32 {
        let table = self.table(table);
        position(&mut self.indexes, IndexDecl { table, order })
    }
}

// The indexes the code under `roots` reads.
fn used<'a>(nodes: &[crate::vm::code::Node], roots: impl Iterator<Item = &'a u32>) -> Vec<u32> {
    use crate::vm::code::Step;
    let mut used = Vec::new();
    let mut stack: Vec<u32> = roots.copied().collect();
    while let Some(node) = stack.pop() {
        let node = &nodes[node as usize];
        if let Step::Expand { index, .. } | Step::Check { index, .. } | Step::Absent { index, .. } =
            node.step
        {
            used.push(index);
        }
        stack.extend(&node.children);
    }
    used.sort_unstable();
    used.dedup();
    used
}

// The register of variable `v` of `rule` if it is a constant: a literal's
// among `consts`, or one of `calls`, which follow them.
fn register(
    rule: &Rule,
    v: Var,
    consts: &[(Literal, bool)],
    calls: &mut Vec<(ExternId, Vec<u32>)>,
) -> Option<u32> {
    if let Some(literal) = &rule.constants[v as usize] {
        return consts
            .iter()
            .position(|(c, id)| c == literal && *id == rule.id_constants[v as usize])
            .map(|r| r as u32);
    }
    let (prim, args) = rule.computed[v as usize].as_ref()?;
    let args = (args.iter())
        .map(|&arg| register(rule, arg, consts, calls))
        .collect::<Option<Vec<u32>>>()?;
    Some(consts.len() as u32 + position(calls, (*prim, args)))
}

fn position<T: PartialEq>(items: &mut Vec<T>, item: T) -> u32 {
    let at = items.iter().position(|x| *x == item).unwrap_or_else(|| {
        items.push(item);
        items.len() - 1
    });
    at as u32
}

// Plans every ruleset into one program file, and returns it with the
// database ids of its tables and primitives.
pub(crate) fn compile(
    sources: &[Source<'_>],
    schema: Schema<'_>,
    keep_table: impl Fn(TableId) -> bool,
) -> Result<(ProgramFile, Vec<TableId>, Vec<ExternId>), Error> {
    let mut syms = Symmetries::new(schema);
    let mut rulesets: Vec<Vec<Rule>> = Vec::new();
    for source in sources {
        let mut rules: Vec<Rule> = source.rules.iter().map(|&rule| rule.clone()).collect();
        for rule in &mut rules {
            hir::check_contexts(rule, schema)?;
            simplify(rule, schema, &syms);
        }
        if source.relaxed {
            extract_symmetries(&mut rules, schema, &mut syms);
        }
        rulesets.push(rules);
    }
    // Every symmetry is known now; simplify again modulo all of them.
    for (source, rules) in sources.iter().zip(&mut rulesets) {
        for rule in rules.iter_mut() {
            simplify(rule, schema, &syms);
        }
        rules.retain(|rule| source.query || !rule.actions.is_empty());
        rules.iter_mut().for_each(|rule| hoist(rule, schema));
    }
    let mut pure: HashSet<ExternId, FxBuildHasher> = HashSet::default();
    for rule in rulesets.iter().flatten() {
        pure.extend(rule.computed.iter().flatten().map(|(prim, _)| *prim));
        if rule.contexts().0 == crate::Context::Pure {
            pure.extend(rule.premise.iter().filter_map(|atom| match atom.target {
                hir::Target::Prim(prim) => Some(prim),
                hir::Target::Table(_) => None,
            }));
        }
    }
    for rule in rulesets.iter_mut().flatten() {
        hir::share_actions(rule, schema, &pure);
        simplify(rule, schema, &syms);
    }
    let (mut symbols, mut nodes) = (Symbols::default(), Vec::new());
    let mut decls = Vec::new();
    for (source, rules) in sources.iter().zip(&rulesets) {
        let variants: Vec<_> = (rules.iter().enumerate())
            .flat_map(|(i, rule)| seminaive::variants(i, rule, &syms, schema))
            .collect();
        let mut consts = Vec::new();
        for rule in rules {
            for (literal, &id) in rule.constants.iter().zip(&rule.id_constants) {
                if let Some(literal) = literal {
                    position(&mut consts, (literal.clone(), id));
                }
            }
        }
        let unit = position(&mut consts, (Literal::Unit, false));
        // The constants a ruleset computes, after its literals.
        let mut calls: Vec<(ExternId, Vec<u32>)> = Vec::new();
        let regs: Vec<Vec<Option<u32>>> = (rules.iter())
            .map(|rule| {
                (0..rule.constants.len() as Var)
                    .map(|v| register(rule, v, &consts, &mut calls))
                    .collect()
            })
            .collect();
        let width = (consts.len() + calls.len()) as u32;
        let mut plan = |variants: &[seminaive::Variant]| {
            let states = (variants.iter().enumerate())
                .map(|(i, variant)| {
                    let rule = variant.rule;
                    order::State::new(i, &rules[rule], regs[rule].clone())
                })
                .collect();
            let mut trie = trie::Trie {
                schema,
                syms: &syms,
                rules,
                variants,
                symbols: &mut symbols,
                nodes: &mut nodes,
                unit,
            };
            trie.children(states, width)
        };
        let roots = plan(&variants)?;
        // A ruleset's first run finds every row new: one variant per rule,
        // reading all rows, finds the same matches once.
        // Rules that run naively have that variant only.
        let naive: Vec<_> = (0..rules.len())
            .map(|i| seminaive::naive(i, &rules[i]))
            .collect();
        let first = if rules.iter().all(|rule| rule.naive) {
            Vec::new()
        } else {
            plan(&naive)?
        };
        let used = used(&nodes, roots.iter().chain(&first));

        decls.push(RulesetDecl {
            name: source.name.to_owned(),
            roots,
            first,
            used,
            rules: rules.iter().map(|rule| rule.name.clone()).collect(),
            calls: (calls.into_iter())
                .map(|(prim, args)| (symbols.prim(prim), args))
                .collect(),
            id_consts: consts
                .iter()
                .enumerate()
                .filter_map(|(r, (_, id))| id.then_some(r as u32))
                .collect(),
            consts: consts.into_iter().map(|(literal, _)| literal).collect(),
            members: source.members.to_vec(),
            once: source.once,
            colored: source.colored,
        });
    }
    // A table keeps its symmetries even when no rule is left to read it.
    for (table, _) in schema.tables() {
        if keep_table(table) || !syms.of(table).is_empty() {
            symbols.table(table);
        }
    }
    for group in &schema.db.groups {
        symbols.table(group.keyed);
        for member in &group.members {
            symbols.table(member.table);
        }
    }
    let (sorts, consts, tables, groups, externs) = declare(schema, &mut symbols, &syms)?;
    let file = ProgramFile {
        sorts,
        consts,
        tables,
        groups,
        externs,
        indexes: symbols.indexes,
        nodes,
        rulesets: decls,
    };
    Ok((file, symbols.tables, symbols.externs))
}

// The constants of a merge whose result is of `sort`, in order, with their
// sorts.
fn merge_constants(
    merge: &Merge,
    sort: SortId,
    schema: Schema<'_>,
    out: &mut Vec<(Value, SortId)>,
) {
    let (args, sorts) = match merge {
        Merge::Const(value) => return out.push((*value, sort)),
        Merge::Prim(prim, args) => (args, &schema.primitive(*prim).1.inputs[..]),
        Merge::Function(table, args) => (args, schema.table(*table).columns()),
        _ => return,
    };
    for (arg, &sort) in args.iter().zip(sorts) {
        merge_constants(arg, sort, schema, out);
    }
}

// Declares `sort` (and any inner sorts of a built-in container sort first)
// and returns its position in `sorts`.
fn declare_sort(schema: Schema<'_>, sorts: &mut Vec<SortId>, sort: SortId) -> u32 {
    if let Some(at) = sorts.iter().position(|&s| s == sort) {
        return at as u32;
    }
    if let Some((_, inner)) = sort::container_spec(schema.sort(sort).arcsort()) {
        for elem in inner {
            if let Some(elem_id) = schema.sort_named(elem.name()) {
                declare_sort(schema, sorts, elem_id);
            }
        }
    }
    position(sorts, sort)
}

// The declarations of the tables the code refers to, of the tables and
// primitives their merges refer to, and of the sorts of all of them.
fn declare(
    schema: Schema<'_>,
    symbols: &mut Symbols,
    syms: &Symmetries,
) -> Result<Declared, Error> {
    let (mut sorts, mut consts): (Vec<SortId>, Vec<ConstDecl>) = (Vec::new(), Vec::new());
    let mut constant =
        |value: Value, sort: SortId, sorts: &mut Vec<SortId>| -> Result<Value, Error> {
            let value = sort::constant(schema.db, sort, value)?;
            let sort = declare_sort(schema, sorts, sort);
            Ok(Value::new(position(&mut consts, ConstDecl { sort, value })))
        };
    let mut tables = Vec::new();
    while tables.len() < symbols.tables.len() {
        let id = symbols.tables[tables.len()];
        let table = schema.table(id);
        let output = table.columns().last().copied();
        let mut found = Vec::new();
        if let (Some(merge), Some(output)) = (table.merge(), output) {
            merge_constants(merge, output, schema, &mut found);
        }
        let found: Vec<Value> = (found.into_iter())
            .map(|(value, sort)| constant(value, sort, &mut sorts))
            .collect::<Result<_, _>>()?;
        let merge = table.merge().map(|merge| {
            let symbols = RefCell::new(&mut *symbols);
            let mut table = |t| TableId::new(symbols.borrow_mut().table(t) as usize);
            let mut prim = |e| ExternId::new(symbols.borrow_mut().prim(e) as usize);
            let mut found = found.iter().copied();
            let mut konst = |_| found.next().expect("one index per constant");
            map_merge(merge, &mut table, &mut prim, &mut konst)
        });
        let default = match (table.default_value(), output) {
            (Some(value), Some(output)) => Some(constant(value, output, &mut sorts)?.raw()),
            _ => None,
        };
        let columns = table.columns().iter();
        tables.push(TableDecl {
            name: table.name().to_owned(),
            kind: table.kind(),
            columns: columns
                .map(|&sort| declare_sort(schema, &mut sorts, sort))
                .collect(),
            keys: table.key_arity(),
            merge,
            shapes: table.shapes().to_vec(),
            symmetries: syms.of(id).to_vec(),
            cost: table.cost(),
            unextractable: table.is_unextractable(),
            default,
        });
    }
    let groups = (schema.db.groups.iter())
        .map(|group| GroupDecl {
            sort: declare_sort(schema, &mut sorts, group.sort),
            keyed: symbols.table(group.keyed),
            members: group
                .members
                .iter()
                .map(|m| symbols.table(m.table))
                .collect(),
        })
        .collect();
    let externs = (symbols.externs.iter())
        .map(|&prim| {
            let (name, signature) = schema.primitive(prim);
            let inputs = signature.inputs.iter();
            ExternDecl {
                name: name.to_owned(),
                inputs: inputs
                    .map(|&sort| declare_sort(schema, &mut sorts, sort))
                    .collect(),
                output: declare_sort(schema, &mut sorts, signature.output),
                required: 0,
            }
        })
        .collect();
    let sorts = (sorts.iter())
        .map(|&sort_id| {
            let sort = schema.sort(sort_id);
            let class = match sort.kind() {
                SortKind::Eq => SortClass::Eq,
                SortKind::Base(_) => SortClass::Base,
                SortKind::Container(_) => SortClass::Container,
            };
            let container = sort::container_spec(sort.arcsort()).map(|(spec, inner)| {
                let args = inner
                    .iter()
                    .map(|elem| {
                        let elem_id = schema.sort_named(elem.name()).expect("an inner sort");
                        sorts
                            .iter()
                            .position(|&s| s == elem_id)
                            .expect("inner sort precedes container") as u32
                    })
                    .collect();
                (spec, args)
            });
            let name = sort.name().to_owned();
            SortDecl {
                name,
                class,
                container,
            }
        })
        .collect();
    Ok((sorts, consts, tables, groups, externs))
}

// The sorts, constants, tables and primitives of a program file.
type Declared = (
    Vec<SortDecl>,
    Vec<ConstDecl>,
    Vec<TableDecl>,
    Vec<GroupDecl>,
    Vec<ExternDecl>,
);
