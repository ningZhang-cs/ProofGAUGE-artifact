use vstd::prelude::*;


fn main() {}

verus! {

// Keep numerator and denominator together when scaling a ratio.
spec fn double_ratio(r: (int, int)) -> (int, int) {
    (2 * r.0, 2 * r.1)
}

proof fn two_mul_with_bit0(r: (int, int))
    requires r.1 != 0,
    ensures double_ratio(r).0 / double_ratio(r).1 == r.0 / r.1
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse_div, lemma_mod_bound};
    let x1 = r.0;
    let y1 = r.1;
    let d = if y1 > 0 { y1 } else { -y1 };
    let q = x1 / d;
    let r = x1 % d;
    lemma_fundamental_div_mod(x1, d);
    lemma_mod_bound(x1, d);
    assert(2 * x1 == q * (2 * d) + 2 * r) by (nonlinear_arith)
        requires x1 == d * q + r;
    lemma_fundamental_div_mod_converse_div(2 * x1, 2 * d, q, 2 * r);
    if y1 < 0 {
        assert(x1 / y1 == -(x1 / d)) by (nonlinear_arith) requires y1 < 0, d == -y1;
        assert((2 * x1) / (2 * y1) == -((2 * x1) / (2 * d))) by (nonlinear_arith) requires y1 < 0, d == -y1;
    }
}

}
