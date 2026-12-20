use vstd::prelude::*;


fn main() {}

verus! {

// A total quotient for callers that use zero to represent an unavailable divisor.
spec fn safe_quotient(x: int, y: int) -> int {
    if y == 0 { 0 } else { x / y }
}

proof fn two_mul_with_bit0(x1: int, y1: int)
    ensures if y1 == 0 { safe_quotient(2 * x1, 2 * y1) == 0 }
            else { safe_quotient(2 * x1, 2 * y1) == safe_quotient(x1, y1) }
{
}

}
