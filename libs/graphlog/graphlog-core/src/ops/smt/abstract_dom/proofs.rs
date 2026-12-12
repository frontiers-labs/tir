use super::BvDomain;

fn represents(d: &BvDomain, x: u64, signed: i64) -> bool {
    x & d.zeros == 0
        && x & d.ones == d.ones
        && d.umin <= x
        && x <= d.umax
        && d.smin <= signed
        && signed <= d.smax
}

#[kani::proof]
fn normalize_preserves_values() {
    let width: u32 = kani::any();
    kani::assume(width > 0 && width <= 64);
    let modulus = 1i128 << width;
    let mask = (modulus - 1) as u64;
    let x: u64 = kani::any();
    kani::assume(x <= mask);
    let signed = if i128::from(x) < modulus / 2 {
        x as i64
    } else {
        (i128::from(x) - modulus) as i64
    };

    let mut domain = BvDomain {
        width,
        mask,
        zeros: kani::any(),
        ones: kani::any(),
        umin: kani::any(),
        umax: kani::any(),
        smin: kani::any(),
        smax: kani::any(),
    };
    kani::assume(represents(&domain, x, signed));
    kani::cover!(width == 64 && signed == i64::MIN);
    kani::cover!(width == 1 && x == 0);

    assert!(domain.normalize());
    assert!(domain.width == width && domain.mask == mask);
    assert!(represents(&domain, x, signed));
    if let Some(c) = domain.as_const() {
        assert_eq!(c, x);
    }
    kani::cover!(domain.as_const().is_some());
    kani::cover!(domain.as_const().is_none());
}
