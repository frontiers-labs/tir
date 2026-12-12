use super::*;

#[kani::proof]
#[kani::unwind(6)]
fn index_terms_survive_encoding() {
    let v: u32 = kani::any();
    let binder: bool = kani::any();
    let term = if binder {
        Cell::Reg(v)
    } else {
        Cell::Const(ConstVal::Raw(v))
    };
    let mut w = Writer::new();
    term.encode(&mut w);
    let mut r = Reader::new(&w.buf);
    let got = Cell::decode(r.u8().unwrap(), &mut r).unwrap();
    assert_eq!(r.remaining(), 0);
    let regs: [u32; 2] = kani::any();
    let value = got.resolve(&regs, |_| unreachable!());
    if !binder {
        assert_eq!(value.unwrap(), v);
    } else if v < 2 {
        assert_eq!(value.unwrap(), regs[v as usize]);
    } else {
        assert!(matches!(value, Err(Error::InvalidRegister(r)) if r==v));
    }
    kani::cover!(binder && v == 1 && regs[0] != regs[1]);
    match got {
        Cell::Reg(i) => assert!(binder && i == v),
        Cell::Const(ConstVal::Raw(n)) => assert!(!binder && n == v),
        _ => unreachable!(),
    }
    kani::cover!(binder && v == u32::MAX);
    kani::cover!(!binder && v == u32::MAX);
}

#[kani::proof]
#[kani::unwind(6)]
fn index_filter_binding_survives_encoding() {
    let (col, reg, v): (u8, u32, u32) = kani::any();
    let filters = [
        ColFilter::EqReg { col, reg },
        ColFilter::EqConst {
            col,
            val: ConstVal::Raw(v),
        },
    ];
    let binds = [ColBind { col, reg }];
    let mut w = Writer::new();
    encode_filters_binds(&mut w, &filters, &binds);
    let mut r = Reader::new(&w.buf);
    let (f, b) = decode_filters_binds(&mut r).unwrap();
    assert_eq!(f[..], filters[..]);
    assert_eq!(b[..], binds[..]);
    assert_eq!(r.remaining(), 0);
    kani::cover!(col == u8::MAX && reg == u32::MAX && v == 0);
}
