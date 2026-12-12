use super::*;

#[kani::proof]
#[kani::unwind(6)]
fn indexed_keys() {
    let [i, j, x, y, z]: [u32; 5] = kani::any();
    let a = ordered_keys(
        &[
            nat_key(i.into()).unwrap(),
            nat_key(j.into()).unwrap(),
            ConstVal::Raw(x),
            ConstVal::Raw(y),
        ],
        2,
    );
    let b = ordered_keys(
        &[
            ConstVal::Raw(i),
            ConstVal::Raw(z),
            ConstVal::Raw(x),
            ConstVal::Raw(y),
        ],
        2,
    );
    assert_eq!(a[0], ConstVal::Raw(x));
    assert_eq!(a[1], ConstVal::Raw(y));
    assert_eq!(a[2], ConstVal::Raw(i));
    assert_eq!(a[3], ConstVal::Raw(j));
    assert_eq!(a == b, j == z);
    kani::cover!(i == u32::MAX && j != z);
    kani::cover!(j == z);
}

#[kani::proof]
#[kani::unwind(4)]
fn natural_range() {
    let n: i64 = kani::any();
    match nat_key(n) {
        Ok(ConstVal::Raw(v)) => assert_eq!(i64::from(v), n),
        Err(_) => assert!(n < 0 || n > u32::MAX as i64),
        _ => unreachable!(),
    }
    kani::cover!(n == 4294967296);
}

#[kani::proof]
#[kani::unwind(5)]
fn operand_encoding() {
    let (x, y, w): (u64, u64, u32) = kani::any();
    let source = [u64::from(w), x, y];
    let values = bit_operands(ScalarArithOp::BitsSub, &source, |arg, ty| Ok((*arg, ty))).unwrap();
    assert_eq!(
        values[..],
        [(u64::from(w), Type::Nat), (x, Type::Bits), (y, Type::Bits)]
    );
    kani::cover!(x != y && w == 64);
}

#[kani::proof]
#[kani::unwind(32)]
fn modular_fold() {
    let (w, x, y): (u32, i64, i64) = kani::any();
    let from = bit_operation("std::bits::from_int").unwrap();
    let to = bit_operation("std::bits::to_int").unwrap();
    assert_eq!(from, ScalarArithOp::IntToBits);
    assert_eq!(to, ScalarArithOp::BitsToInt);
    let convert = |i| from.bit_word(&[w, i], |id| Some([x, y][id as usize]), |_| unreachable!());
    if w == 0 || w > 64 {
        assert!(convert(0).is_none());
        kani::cover!(w > 64);
        return;
    }
    let mask = (1u128 << w) - 1;
    let a = convert(0).unwrap();
    let b = convert(1).unwrap();
    assert_eq!(u128::from(a), x as u128 & mask);
    assert_eq!(u128::from(b), y as u128 & mask);
    let left = u128::from(a);
    let right = u128::from(b);
    let choice: u8 = kani::any();
    let (op, spec) = match choice {
        0 => (bit_operation("std::bits::add_wrapping"), left + right),
        1 => (
            bit_operation("std::bits::sub_wrapping"),
            left + (mask + 1) - right,
        ),
        2 => (bit_operation("std::bits::mul_wrapping"), left * right),
        3 => (bit_operation("std::bits::and"), left & right),
        4 => (bit_operation("std::bits::or"), left | right),
        5 => (bit_operation("std::bits::xor"), left ^ right),
        _ => (
            bit_operation("std::bits::shl"),
            if right >= 64 { 0 } else { left << right },
        ),
    };
    let op = op.unwrap();
    let decoded = ScalarArithOp::from_u8(op as u8).unwrap();
    let folded = decoded
        .bit_word(
            &[w, 0, 1],
            |_| unreachable!(),
            |id| Some((u64::from(w), [a, b][id as usize])),
        )
        .unwrap();
    let literal = to
        .bit_word(
            &[w, 0],
            |_| unreachable!(),
            |id| Some((u64::from(w), [folded][id as usize])),
        )
        .unwrap() as i64;
    assert_eq!(u128::from(literal as u64), spec & mask);
    kani::cover!(w == 8 && choice == 0 && left + right > mask);
    kani::cover!(w == 64 && choice == 2 && left * right > mask);
    kani::cover!(choice == 1 && x != y);
}
