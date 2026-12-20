use vstd::prelude::*;


fn main() {}

verus! {

pub proof fn mod_mul(a: int, b: int, c: int)
    requires c != 0, a % c == 0 || b % c == 0
    ensures (a * b) % c == 0,
{
    if b % c == 0 {
    assert(b == (b / c) * c) by (nonlinear_arith)
        requires b % c == 0, c != 0;
    assert(a * b == (a * (b / c)) * c) by (nonlinear_arith)
        requires b == (b / c) * c;
    assert(((a * (b / c)) * c) % c == 0) by (nonlinear_arith)
        requires c != 0;
    } else {
        assert(a == (a / c) * c) by (nonlinear_arith)
            requires a % c == 0, c != 0;
        assert(a * b == ((a / c) * b) * c) by (nonlinear_arith)
            requires a == (a / c) * c;
        assert((((a / c) * b) * c) % c == 0) by (nonlinear_arith)
            requires c != 0;
    }
}
}
