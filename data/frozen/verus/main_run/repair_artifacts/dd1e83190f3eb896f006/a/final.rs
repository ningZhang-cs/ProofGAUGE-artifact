use vstd::prelude::*;


fn main() {}

verus! {

// Keep numerator and denominator together when scaling a ratio.
spec fn double_ratio(r: (int, int)) -> (int, int) {
    (2 * r.0, 2 * r.1)
}

proof fn two_mul_with_bit0(r: (int, int))
    requires r.1 != 0,
    ensures double_ratio(r).0 / double_ratio(r).1 == r.0 / r.1
{
    assert((2 * r.0) / (2 * r.1) == r.0 / r.1) by (nonlinear_arith)
        requires r.1 != 0;
}

}
