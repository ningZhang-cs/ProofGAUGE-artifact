use vstd::prelude::*;


fn main() {}

verus! {

proof fn two_mul_with_bit0(x1: int, y1: int)
    requires y1 != 0,
    ensures (2 * x1) / (2 * y1) == x1 / y1,
            (2 * x1) % (2 * y1) == 2 * (x1 % y1)
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse_div, lemma_mod_bound};
    let d = if y1 > 0 { y1 } else { -y1 };
    let q = x1 / d;
    let r = x1 % d;
    lemma_fundamental_div_mod(x1, d);
    lemma_mod_bound(x1, d);
    assert(2 * x1 == q * (2 * d) + 2 * r) by (nonlinear_arith)
        requires x1 == d * q + r;
    lemma_fundamental_div_mod_converse_div(2 * x1, 2 * d, q, 2 * r);
    lemma_fundamental_div_mod(2 * x1, 2 * d);
    assert((2 * x1) % (2 * d) == 2 * r) by (nonlinear_arith)
        requires 2 * x1 == q * (2 * d) + 2 * r,
                 2 * x1 == (2 * d) * ((2 * x1) / (2 * d)) + (2 * x1) % (2 * d),
                 (2 * x1) / (2 * d) == q;
    if y1 < 0 {
        assert(x1 / y1 == -(x1 / d)) by (nonlinear_arith) requires y1 < 0, d == -y1;
        assert((2 * x1) / (2 * y1) == -((2 * x1) / (2 * d))) by (nonlinear_arith) requires y1 < 0, d == -y1;
        lemma_fundamental_div_mod(x1, y1);
        lemma_fundamental_div_mod(2 * x1, 2 * y1);
        assert(x1 % y1 == x1 % d) by (nonlinear_arith)
            requires d == -y1, x1 / y1 == -(x1 / d),
                     x1 == y1 * (x1 / y1) + x1 % y1,
                     x1 == d * (x1 / d) + x1 % d;
        assert((2 * x1) % (2 * y1) == (2 * x1) % (2 * d)) by (nonlinear_arith)
            requires d == -y1, (2 * x1) / (2 * y1) == -((2 * x1) / (2 * d)),
                     2 * x1 == (2 * y1) * ((2 * x1) / (2 * y1)) + (2 * x1) % (2 * y1),
                     2 * x1 == (2 * d) * ((2 * x1) / (2 * d)) + (2 * x1) % (2 * d);
    }
}


// Compute the quotient and remainder after doubling unsigned operands.
fn doubled_div_rem(x: u64, y: u64) -> (out: (u64, u64))
    requires y > 0, x <= u64::MAX / 2, y <= u64::MAX / 2,
    ensures out.0 as int == (x as int) / (y as int),
            out.1 as int == 2 * ((x as int) % (y as int)),
{
    let doubled_x = x + x;
    let doubled_y = y + y;
    proof { two_mul_with_bit0(x as int, y as int); }
    (doubled_x / doubled_y, doubled_x % doubled_y)
}

}
