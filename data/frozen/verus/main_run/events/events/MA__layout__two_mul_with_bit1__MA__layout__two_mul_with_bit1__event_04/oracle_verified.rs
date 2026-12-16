use vstd::prelude::*;


fn main() {}

verus! {

proof fn two_mul_with_bit1(n: int, d: int)
    requires n % 2 == 1, d % 2 == 0, d != 0,
    ensures n / d == (n / 2) / (d / 2)
{
    let x = n / 2;
    let y = d / 2;
    assert(n == 2 * x + 1 && d == 2 * y && y != 0) by (nonlinear_arith)
        requires n % 2 == 1, d % 2 == 0, d != 0, x == n / 2, y == d / 2;
    assert((2 * x + 1) / (2 * y) == x / y) by (nonlinear_arith) requires y != 0;
}

}
