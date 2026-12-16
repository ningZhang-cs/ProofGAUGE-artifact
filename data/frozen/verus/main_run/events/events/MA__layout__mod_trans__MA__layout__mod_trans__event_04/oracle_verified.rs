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
    let x = choose |k: int| a == #[trigger] (b * k);
    let y = choose |k: int| b == #[trigger] (c * k);
    assert(a == c * (x * y)) by (nonlinear_arith)
        requires a == b * x, b == c * y;
    assert(divides(c, a));
}

}
