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
    assert((b * d + r) / d == b && (b * d + r) % d == r) by (nonlinear_arith)
        requires b >= 0, d > 0, 0 <= r < d;
}

}
