use vstd::prelude::*;


fn main() {}

verus! {

fn two_mul_with_bit1(x1: u64, y1: u64) -> (q: u64)
    requires y1 != 0,
    ensures q as int == (2 * (x1 as int) + 1) / (2 * (y1 as int))
{
    proof {
        assert((2 * (x1 as int) + 1) / (2 * (y1 as int)) == (x1 as int) / (y1 as int)) by (nonlinear_arith)
            requires y1 != 0;
    }
    x1 / y1
}

}
