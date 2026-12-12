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
