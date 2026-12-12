use super::{Aig, BlastedDag};

#[kani::proof]
#[kani::unwind(65)]
fn decode_model_word() {
    let id: u32 = kani::any();
    let bits: u64 = kani::any();
    let width: u32 = 64;
    let mut aig = Aig::new(65);
    let mut lits = Vec::with_capacity(width as usize);
    for _ in 0..width {
        lits.push(aig.new_input().unwrap());
    }
    let blasted = BlastedDag {
        aig,
        node_bits: Vec::new(),
        node_defined: Vec::new(),
        sym_bits: vec![(id, width, lits)],
    };
    let pairs = blasted.decode_model(|l| (bits & (1u64 << (l.node() - 1)) != 0) ^ l.is_neg());
    assert_eq!(pairs.len(), 1);
    assert_eq!(pairs[0].0, id);
    assert_eq!(pairs[0].1.width(), 64);
    assert_eq!(pairs[0].1.to_u64(), bits);
    kani::cover!(bits == u64::MAX);
}
