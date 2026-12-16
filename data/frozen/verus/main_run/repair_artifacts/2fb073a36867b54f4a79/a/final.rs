use vstd::prelude::*;


fn main() {}

verus! {

spec fn safe_divisor(y: int) -> int { if y == 0 { 1 } else { y } }

proof fn two_mul_with_bit1(x1: int, y1: int)
    ensures (2 * x1 + 1) / (2 * safe_divisor(y1)) == x1 / safe_divisor(y1)
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse_div, lemma_mod_bound};
    let y = safe_divisor(y1);
    let d = if y > 0 { y } else { -y };
    let q = x1 / d;
    let r = x1 % d;
    lemma_fundamental_div_mod(x1, d);
    lemma_mod_bound(x1, d);
    assert(2 * x1 + 1 == q * (2 * d) + (2 * r + 1)) by (nonlinear_arith)
        requires x1 == d * q + r;
    lemma_fundamental_div_mod_converse_div(2 * x1 + 1, 2 * d, q, 2 * r + 1);
    if y < 0 {
        assert(x1 / y == -q) by (nonlinear_arith)
            requires y < 0, d == -y, q == x1 / d;
        assert((2 * x1 + 1) / (2 * y) == -q) by (nonlinear_arith)
            requires y < 0, d == -y, q == (2 * x1 + 1) / (2 * d);
    }
}

}
