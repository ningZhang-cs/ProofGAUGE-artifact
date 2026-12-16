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
        assert(x * y == x) by (nonlinear_arith)
            requires y == 1;
    } else {
        assert(y > 1);
        assert(x < x * y) by (nonlinear_arith)
            requires x > 0, y > 1;
    }
}

}
