use vstd::prelude::*;

fn main() {}

verus! {

proof fn mul_ordering(x: nat, y: nat, z: nat)
    requires
        1 < x && 1 < y,
        x * y == z,
    ensures
        x < z,
        y < z,
{
    assert(x < z) by (nonlinear_arith)
        requires
            0 < x,
            1 < y,
            x * y == z,
    {}
    assert(y < z) by (nonlinear_arith)
        requires
            1 < x,
            0 < y,
            x * y == z,
    {}
}

}
