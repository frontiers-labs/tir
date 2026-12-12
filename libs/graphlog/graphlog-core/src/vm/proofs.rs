use super::*;

#[kani::proof]
#[kani::unwind(3)]
fn singleton_selection() {
    let values: [u32; 3] = kani::any();
    let index: u32 = kani::any();
    kani::assume(index < 3);
    let input = Batch {
        len: 3,
        slots: vec![ColSlot::Col(values.to_vec())],
    };
    let row = input.select_pooled(&[index], &[], Vec::new(), &mut VecPool::default());
    assert_eq!(row.len, 1);
    assert_eq!(row.at(0, 0), values[index as usize]);
    kani::cover!(index == 0);
    kani::cover!(index == 2 && values[0] != values[2]);
}

#[kani::proof]
#[kani::unwind(6)]
fn canonical_index_filter() {
    let [x, y, i, j]: [u32; 4] = kani::any();
    let mut scratch = table_ops::KeyScratch::default();
    let mut probe = table_ops::KeyScratch::default();
    let build = [x, y, i];
    let query = [y, x, j];
    let row = scratch.canonical(&build, Some((0, 1)));
    let key = probe.canonical(&query, Some((0, 1)));
    assert_eq!(row[2], i);
    assert_eq!(
        row[0] == key[0] && row[1] == key[1] && row[2] == key[2],
        i == j
    );

    let constant = [ResolvedFilter::EqVal { col: 2, val: j }];
    let bound = [ResolvedFilter::EqBatchReg { col: 2, reg: 0 }];
    assert_eq!(
        matches_cells(&constant, usize::MAX, |c| row[c], |_| unreachable!()),
        i == j
    );
    assert_eq!(
        matches_cells(&bound, usize::MAX, |c| row[c], |r| [j][r]),
        i == j
    );
    kani::cover!(x > y && i == j);
    kani::cover!(x < y && i != j);
}

#[kani::proof]
#[kani::unwind(6)]
fn vm_outcomes() {
    let roots: [u32; 3] = kani::any();
    let ok: [bool; 3] = kani::any();
    let mut terms = Vec::new();
    let mut outcomes = Vec::new();
    for i in 0..3 {
        let root = roots[i];
        let result = if ok[i] {
            Ok(root)
        } else {
            Err(Error::Unextractable { id: root })
        };
        record_extraction(&mut outcomes, &mut terms, TableId(i as u32), root, result);
    }
    assert_eq!(outcomes.len(), 3);
    let mut n = 0;
    for i in 0..3 {
        assert_eq!(outcomes[i].root, roots[i]);
        assert_eq!(outcomes[i].table, TableId(i as u32));
        match outcomes[i].result {
            Ok(j) => {
                assert!(ok[i] && j == n && terms[j] == roots[i]);
                n += 1;
            }
            Err(Error::Unextractable { id }) => assert!(!ok[i] && id == roots[i]),
            _ => unreachable!(),
        }
    }
    assert_eq!(terms.len(), n);
    kani::cover!(ok[0] && !ok[1] && ok[2] && roots[0] != roots[2]);
}
