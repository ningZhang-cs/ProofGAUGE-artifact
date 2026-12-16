use vstd::prelude::*;


fn main() {}

verus! {

proof fn two_mul_with_bit0(x1: int, y1: int)
    requires y1 != 0,
    ensures (2 * x1) / (2 * y1) == x1 / y1,
            (2 * x1) % (2 * y1) == 2 * (x1 % y1)
{
    assert((2 * x1) / (2 * y1) == x1 / y1) by (nonlinear_arith)
        requires y1 != 0;
    assert((2 * x1) % (2 * y1) == 2 * (x1 % y1)) by (nonlinear_arith)
        requires y1 != 0, (2 * x1) / (2 * y1) == x1 / y1;
}


// Compute the quotient and remainder after doubling unsigned operands.
fn doubled_div_rem(x: u64, y: u64) -> (out: (u64, u64))
    requires y > 0, x <= u64::MAX / 2, y <= u64::MAX / 2,
    ensures out.0 as int == (x as int) / (y as int),
            out.1 as int == 2 * ((x as int) % (y as int)),
{
    let doubled_x = x + x;
    let doubled_y = y + y;
    proof { two_mul_with_bit0(x as int, y as int); }
    (doubled_x / doubled_y, doubled_x % doubled_y)
}

}
