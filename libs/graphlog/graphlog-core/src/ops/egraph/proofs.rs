use super::*;

// Three acyclic classes. Class zero is a leaf. Class one is either a
// leaf or a fork of two zeros. Class two has two arbitrary earlier children.
#[kani::proof]
#[kani::unwind(12)]
fn selected_unfolding() {
    let left = u32::from(kani::any::<bool>());
    let right = u32::from(kani::any::<bool>());
    let fork: bool = kani::any();
    let limit: usize = kani::any();
    let reaches_one = left == 1 || right == 1;
    let reaches_zero = left == 0 || right == 0 || fork;
    let size = 1 + usize::from(reaches_one) + usize::from(reaches_zero);
    let mut states = [Visit::New; 3];

    let mut built = [false; 3];
    let mut memo = [None; 3];
    let edges = |ec| match ec {
        2 => Some([left, right]),
        1 if fork => Some([0, 0]),
        _ => None,
    };
    let result = walk_selected(
        2,
        limit,
        &mut states,
        &mut memo,
        |ec, cursor| {
            let next = edges(ec).and_then(|children| children.get(cursor.column).copied());
            cursor.column += 1;
            Ok(next)
        },
        |ec, memo: &[Option<u64>]| {
            assert!(!built[ec as usize]);
            let tree = if let Some([a, b]) = edges(ec) {
                assert!(built[a as usize] && built[b as usize]);
                u64::from(ec + 1)
                    | (memo[a as usize].unwrap() << 2)
                    | (memo[b as usize].unwrap() << if ec == 1 { 4 } else { 8 })
            } else {
                u64::from(ec + 1)
            };
            built[ec as usize] = true;
            Ok(tree)
        },
    );
    if limit < size {
        assert!(matches!(result,Err(Error::ExtractionBudget{limit:k}) if k==limit));
    } else {
        assert!(result.is_ok());
        assert_eq!(built, [reaches_zero, reaches_one, true]);
        assert_eq!(result.unwrap(), size);
        // Disjoint fields encode the root and its ordered subtrees down to leaves.
        let branch = |id: u32| -> u64 {
            if id == 0 {
                1
            } else if fork {
                2 + 4 + 16
            } else {
                2
            }
        };
        assert_eq!(memo[2], Some(3 + 4 * branch(left) + 256 * branch(right)));
    }
    kani::cover!(limit == 3 && left == 1 && right == 1 && fork);
    kani::cover!(limit == 2 && size == 3);
}

#[kani::proof]
#[kani::unwind(6)]
fn ordered_roots() {
    let roots: [u32; 3] = kani::any();
    let missing: u32 = kani::any();
    let result = map_roots(&roots, |id| {
        if id == missing {
            Err(Error::Unextractable { id })
        } else {
            Ok(id)
        }
    });
    assert_eq!(result.len(), roots.len());
    for i in 0..3 {
        match result[i] {
            Ok(id) => assert!(roots[i] == id && id != missing),
            Err(Error::Unextractable { id }) => assert!(id == missing && roots[i] == id),
            _ => unreachable!(),
        }
    }
    kani::cover!(roots[0] != missing && roots[1] == missing && roots[2] != missing);
}

#[kani::proof]
#[kani::unwind(6)]
fn cycle_or_missing() {
    let missing: bool = kani::any();
    let mut states = [Visit::New; 2];
    let result = walk_selected(
        0,
        usize::MAX,
        &mut states,
        &mut [None::<()>; 2],
        |ec, _| {
            if ec == 1 && missing {
                return Err(Error::Unextractable { id: ec });
            }
            Ok(Some(1 - ec))
        },
        |_, _| unreachable!(),
    );
    if missing {
        assert!(matches!(result, Err(Error::Unextractable { id: 1 })));
    } else {
        assert!(matches!(result, Err(Error::ExtractionCycle { id: 0 })));
    }
    kani::cover!(missing);
    kani::cover!(!missing);
}

#[kani::proof]
#[kani::unwind(5)]
fn shared_reference() {
    let a: u32 = kani::any();
    let b: u32 = kani::any();
    let id = u32::from(kani::any::<bool>());
    let memo = [Some(Arc::new(a)), Some(Arc::new(b))];
    let x = shared_child(&memo, id);
    let y = shared_child(&memo, id);
    assert_eq!(*x, if id == 0 { a } else { b });
    assert!(Arc::ptr_eq(&x, &y));
    assert!(!Arc::ptr_eq(&x, &shared_child(&memo, 1 - id)));
    kani::cover!(a == b && id == 1);
}
