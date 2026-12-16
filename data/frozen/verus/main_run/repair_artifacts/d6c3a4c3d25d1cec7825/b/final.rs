use vstd::prelude::*;


fn main() {}

verus! {

// A total quotient for callers that use zero to represent an unavailable divisor.
spec fn safe_quotient(x: int, y: int) -> int {
    if y == 0 { 0 } else { x / y }
}

proof fn two_mul_with_bit0(x1: int, y1: int)
    ensures if y1 == 0 { safe_quotient(2 * x1, 2 * y1) == 0 }
            else { safe_quotient(2 * x1, 2 * y1) == safe_quotient(x1, y1) }
{
    if y1 != 0 {
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse_div, lemma_mod_bound};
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

}
