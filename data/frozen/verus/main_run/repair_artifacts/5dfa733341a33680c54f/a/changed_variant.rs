use vstd::prelude::*;

fn main() {}

verus! {

// A divisor is represented by an explicit integer multiplier.
pub open spec fn divides(d: int, n: int) -> bool {
    exists |k: int| n == #[trigger] (d * k)
}

pub proof fn mod_trans(a: int, b: int, c: int)
    requires divides(b, a), divides(c, b),
    ensures divides(c, a)
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b, c);
    assert(a == c * ((b / c) * (a / b))) by (nonlinear_arith)
        requires a == b * (a / b), b == c * (b / c);
    assert(a % c == 0) by (nonlinear_arith)
        requires c != 0, a == c * ((b / c) * (a / b));
}

}
