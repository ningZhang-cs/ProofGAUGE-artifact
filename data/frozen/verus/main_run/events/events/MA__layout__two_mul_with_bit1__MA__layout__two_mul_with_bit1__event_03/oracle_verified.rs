use vstd::prelude::*;


fn main() {}

verus! {

spec fn safe_divisor(y: int) -> int { if y == 0 { 1 } else { y } }

proof fn two_mul_with_bit1(x1: int, y1: int)
    ensures (2 * x1 + 1) / (2 * safe_divisor(y1)) == x1 / safe_divisor(y1)
{
    let d = safe_divisor(y1);
    assert(d != 0);
    assert((2 * x1 + 1) / (2 * d) == x1 / d) by (nonlinear_arith) requires d != 0;
}

}
