use vstd::prelude::*;

fn main() {}

verus! {

proof fn mul_ordering(x: nat, y: nat, z: nat)
    requires
        0 < x && 0 < y,
        x * y == z,
    ensures
        x <= z,
        y == 1 ==> x == z,
        1 < y ==> x < z,
{
    if y == 1 {
        assert(x == z) by (nonlinear_arith)
            requires y == 1, x * y == z,
        {}
    } else {
        assert(1 < y);
        assert(x < z) by (nonlinear_arith)
            requires 0 < x, 1 < y, x * y == z,
        {}
    }
}

}
