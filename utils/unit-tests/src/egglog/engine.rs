use tir_egglog::extract::DEFAULT_COST_MODEL;
use tir_egglog::sort::{BigInt, Container, MapKind, SetKind, VecKind};
use tir_egglog::{
    Color, Database, ExtractRoot, Literal, LoadError, Merge, Program, SortKind, Term,
};

#[test]
fn congruence_rebuild_merge_unique_and_watch() {
    let mut db = Database::new();
    let e = db.add_sort("E", SortKind::Eq);
    let i64_s = db.sort("i64").unwrap();
    let num = db.add_constructor("Num", &[i64_s], e);
    let add = db.add_constructor("Add", &[e, e], e);
    let min_prim = db
        .schema()
        .primitives("min")
        .find(|&p| db.schema().primitive(p).1.output == i64_s)
        .unwrap();
    let cost = db.add_function(
        "Cost",
        &[e],
        i64_s,
        Merge::Prim(min_prim, vec![Merge::Old, Merge::New]),
    );
    let unique = db.add_function("Unique", &[i64_s], i64_s, Merge::AssertEq);

    db.watch_rows(cost);
    let a = db.entry(num, &[db.base(1_i64)]).unwrap();
    let b = db.entry(num, &[db.base(2_i64)]).unwrap();
    let s1 = db.entry(add, &[a, a]).unwrap();
    let s2 = db.entry(add, &[b, a]).unwrap();
    assert_ne!(db.find(s1), db.find(s2));

    db.insert(cost, &[s1, db.base(10_i64)]).unwrap();
    db.insert(cost, &[s2, db.base(3_i64)]).unwrap();
    assert_eq!(db.take_row_changes(cost).len(), 2);

    // Unioning a == b must propagate congruence Add(a,a) == Add(b,a) and merge Cost with min(10, 3) = 3.
    db.union(a, b);
    db.rebuild().unwrap();
    assert_eq!(db.find(s1), db.find(s2));
    assert_eq!(db.base_value::<i64>(db.lookup(cost, &[s1]).unwrap()), 3);

    // AssertEq merge rejects conflicting values on the same key.
    db.insert(unique, &[db.base(7_i64), db.base(1_i64)])
        .unwrap();
    db.insert(unique, &[db.base(7_i64), db.base(1_i64)])
        .unwrap();
    assert!(db
        .insert(unique, &[db.base(7_i64), db.base(2_i64)])
        .is_err());
}

#[test]
fn containers_and_bigint_rebuild_through_unions() {
    let mut db = Database::new();
    let e = db.add_sort("E", SortKind::Eq);
    let i64_s = db.sort("i64").unwrap();
    let vec_e = db.add_container_sort::<VecKind>("VecE", &[e]).unwrap();
    let set_e = db.add_container_sort::<SetKind>("SetE", &[e]).unwrap();
    let map_ei = db
        .add_container_sort::<MapKind>("MapEI", &[e, i64_s])
        .unwrap();
    let leaf = db.add_constructor("Leaf", &[i64_s], e);
    let holder = db.add_relation("Holder", &[vec_e, set_e, map_ei]);

    let a = db.entry(leaf, &[db.base(1_i64)]).unwrap();
    let b = db.entry(leaf, &[db.base(2_i64)]).unwrap();
    let v = db.container(Container::<VecKind>::new(vec![a, b], [true, true]));
    let s = db.container(Container::<SetKind>::new(vec![a, b], [true, true]));
    let m = db.container(Container::<MapKind>::new(
        vec![a, db.base(10_i64), b, db.base(20_i64)],
        [true, false],
    ));
    db.insert(holder, &[v, s, m]).unwrap();

    db.union(a, b);
    db.rebuild().unwrap();

    let row = db.rows(holder).next().unwrap();
    let rep = db.find(a);
    assert_eq!(
        db.container_value::<Container<VecKind>>(row[0])
            .unwrap()
            .data,
        vec![rep, rep]
    );
    assert_eq!(
        db.container_value::<Container<SetKind>>(row[1])
            .unwrap()
            .data,
        vec![rep]
    );
    assert_eq!(
        db.container_value::<Container<MapKind>>(row[2])
            .unwrap()
            .data
            .len(),
        2
    );

    let big = db.base(BigInt::new(123456789));
    assert_eq!(db.base_value::<BigInt>(big), BigInt::new(123456789));
}

#[test]
fn flat_colors_isolate_speculative_state_and_recycle_ids() {
    let mut db = Database::new();
    let e = db.add_sort("E", SortKind::Eq);
    let i64_s = db.sort("i64").unwrap();
    let num = db.add_constructor("Num", &[i64_s], e);
    let add = db.add_constructor("Add", &[e, e], e);
    let root = db.add_function("Root", &[i64_s], e, Merge::Union);

    let x = db.entry(num, &[db.base(1_i64)]).unwrap();
    let y = db.entry(num, &[db.base(2_i64)]).unwrap();
    let sum = db.entry(add, &[x, y]).unwrap();
    db.insert(root, &[db.base(0_i64), sum]).unwrap();
    db.rebuild().unwrap();

    // Speculative color sees union + smaller term, while base remains untouched until commit.
    let mark = db.mark();
    let c1 = db.color();
    assert_ne!(c1, Color::BASE);
    db.union_in(c1, sum, x);
    db.rebuild().unwrap();
    assert_eq!(db.find_in(c1, sum), db.find_in(c1, x));
    assert_ne!(db.find(sum), db.find(x));

    // Sibling color does not see c1's speculative unions.
    let c2 = db.color();
    assert_ne!(c2, c1);
    assert_ne!(db.find_in(c2, sum), db.find_in(c2, x));
    db.drop_color(c2);

    // Committing c1 extracts the cheaper leaf `Num(1)` into base and sweeps dead `Add(x, y)`.
    db.commit_extracted_in(
        c1,
        mark,
        &[ExtractRoot::Table(root)],
        &[],
        DEFAULT_COST_MODEL,
    )
    .unwrap();
    let committed = db.lookup(root, &[db.base(0_i64)]).unwrap();
    let ext = tir_egglog::Extractor::new(&db);
    let (dag, term) = ext.best(committed).unwrap();
    let Term::App(head, args) = dag.get(term) else {
        panic!("expected Num term");
    };
    assert_eq!(head, "Num");
    assert_eq!(dag.get(args[0]), &Term::Lit(Literal::Int(1)));
    assert_eq!(db.rows(add).count(), 0);

    // Dropping all colors recycles color slots cleanly on subsequent runs.
    let c3 = db.color();
    db.drop_color(c3);
    let c4 = db.color();
    assert_eq!(c4, c3);
    db.drop_color(c4);
}

#[test]
fn memo_cache_and_malformed_bytecode_errors() {
    let mut db = Database::new();
    let args = [db.base(42_i64)];
    assert!(db
        .memo_result::<i64>("k", &args, Color::BASE, &[1])
        .is_none());
    db.store_memo_result("k", &args, Color::BASE, vec![1], 99_i64);
    assert_eq!(
        db.memo_result::<i64>("k", &args, Color::BASE, &[1]),
        Some(99)
    );
    assert_eq!(db.memo_result::<i64>("k", &args, Color::BASE, &[2]), None);

    assert!(matches!(
        Program::load(b"BAD!", &mut db),
        Err(LoadError::Malformed(_))
    ));
    assert!(matches!(
        Program::load(b"TEGG\x01\x00\x00\x00\x00\x00\x00\x00", &mut db),
        Err(LoadError::Version { found: 1, .. })
    ));
    assert!(matches!(
        Program::load(b"TEGG\x0f\x00\x00\x00", &mut db),
        Err(LoadError::Malformed(_))
    ));
}
