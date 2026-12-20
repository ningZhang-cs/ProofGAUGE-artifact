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
    let k = choose |k: int| a == #[trigger] (b * k);
    let l = choose |l: int| b == #[trigger] (c * l);
    assert(a == c * (l * k)) by (nonlinear_arith)
        requires a == b * k, b == c * l;
    assert(divides(c, a));
}

}
