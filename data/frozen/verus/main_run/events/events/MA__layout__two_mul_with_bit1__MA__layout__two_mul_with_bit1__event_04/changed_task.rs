use vstd::prelude::*;


fn main() {}

verus! {

proof fn two_mul_with_bit1(n: int, d: int)
    requires n % 2 == 1, d % 2 == 0, d != 0,
    ensures n / d == (n / 2) / (d / 2)
{
}

}
