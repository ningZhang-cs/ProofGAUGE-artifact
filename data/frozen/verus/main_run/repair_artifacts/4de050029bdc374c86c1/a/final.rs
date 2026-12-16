use vstd::prelude::*;


fn main() {}

verus! {

proof fn two_mul_with_bit1(n: int, d: int)
    requires n % 2 == 1, d % 2 == 0, d != 0,
    ensures n / d == (n / 2) / (d / 2)
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse_div, lemma_mod_bound};
    let x1 = n / 2;
    let y1 = d / 2;
    lemma_fundamental_div_mod(n, 2);
    lemma_fundamental_div_mod(d, 2);
    assert(n == 2 * x1 + 1);
    assert(d == 2 * y1);
    assert(y1 != 0);
    let d = if y1 > 0 { y1 } else { -y1 };
    let q = x1 / d;
    let r = x1 % d;
    lemma_fundamental_div_mod(x1, d);
    lemma_mod_bound(x1, d);
    assert(2 * x1 + 1 == q * (2 * d) + (2 * r + 1)) by (nonlinear_arith)
        requires x1 == d * q + r;
    lemma_fundamental_div_mod_converse_div(2 * x1 + 1, 2 * d, q, 2 * r + 1);
    if y1 < 0 {
        assert(x1 / y1 == -q) by (nonlinear_arith)
            requires y1 < 0, d == -y1, q == x1 / d;
        assert((2 * x1 + 1) / (2 * y1) == -q) by (nonlinear_arith)
            requires y1 < 0, d == -y1, q == (2 * x1 + 1) / (2 * d);
    }
}

}
