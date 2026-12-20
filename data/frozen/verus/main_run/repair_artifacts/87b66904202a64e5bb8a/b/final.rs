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
    assert(x < x * y) by (nonlinear_arith)
        requires x > 0, y > 1;
    assert(y < x * y) by (nonlinear_arith)
        requires y > 0, x > 1;
}

}
