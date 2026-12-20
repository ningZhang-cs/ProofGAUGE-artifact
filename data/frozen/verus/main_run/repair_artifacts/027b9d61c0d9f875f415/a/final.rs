use vstd::prelude::*;

fn main() {}

verus! {

pub proof fn lemma_div_by_multiple(b: int, d: int, r: int)
    requires
        0 <= b,
        0 < d,
        0 <= r < d,
    ensures
        (b * d + r) / d == b,
        (b * d + r) % d == r,
{
    vstd::arithmetic::div_mod::lemma_div_by_multiple(b, d);
    assert((b * d + r) / d == b && (b * d + r) % d == r) by (nonlinear_arith)
        requires 0 < d, 0 <= r < d;
}

}
