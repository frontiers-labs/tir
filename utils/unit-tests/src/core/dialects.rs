//! Dialect types that have no textual form of their own to check: what a
//! `ptr.p` remembers about its pointee, and how deeply it interns.

use tir::{builtin::IntegerType, ptr::PtrType, Context};

#[test]
fn opaque_and_typed_pointers_are_distinct_and_interned() {
    let context = Context::with_default_dialects();

    let opaque = PtrType::opaque(&context);
    let i32_ty = IntegerType::new(&context, 32);
    let typed = PtrType::typed(&context, i32_ty);

    // Typed pointer remembers its pointee.
    assert_eq!(
        PtrType::view(&context, typed).unwrap().pointee(),
        Some(i32_ty)
    );

    // An opaque pointer carries no pointee.
    assert_eq!(PtrType::view(&context, opaque).unwrap().pointee(), None);

    // Typed and opaque pointers are distinct, identical ones are interned.
    assert_ne!(opaque, typed);
    assert_eq!(PtrType::typed(&context, i32_ty), typed);
}

#[test]
fn deeply_nested_pointers_are_interned() {
    let context = Context::with_default_dialects();
    let build = |depth| {
        let mut ty = IntegerType::new(&context, 32);
        for _ in 0..depth {
            ty = PtrType::typed(&context, ty);
        }
        ty
    };

    assert_eq!(build(10_000), build(10_000));
}

#[test]
fn type_applications_and_ids_are_unique_on_direct_writes() {
    let context = Context::with_default_dialects();
    let first = IntegerType::new(&context, 5);
    let second = IntegerType::new(&context, 10);
    let mut db = context.database_mut();
    let applications = db.table("TypeTerm").unwrap();
    let first = db.base(i64::from(first.number()));
    let second = db.base(i64::from(second.number()));
    let key = |id| {
        let row = db.rows(applications).find(|row| row[2] == id).unwrap();
        [row[0], row[1]]
    };
    let [ctor, args] = key(first);
    let second_key = key(second);
    let other_ctor = db.base(-1i64);
    let before = db.row_count(applications);

    assert!(db.insert(applications, &[ctor, args, second]).is_err());
    assert!(db.insert(applications, &[other_ctor, args, first]).is_err());
    assert_eq!(db.row_count(applications), before);
    assert_eq!(db.lookup(applications, &[ctor, args]), Some(first));
    assert_eq!(db.lookup(applications, &second_key), Some(second));
}
