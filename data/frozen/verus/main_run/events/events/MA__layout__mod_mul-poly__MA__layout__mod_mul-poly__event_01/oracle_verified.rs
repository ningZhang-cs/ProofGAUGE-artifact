use vstd::prelude::*;


fn main() {}

verus! {

pub proof fn mod_mul(a: int, b: int, c: int)
    requires b % c == 0, c != 0
    ensures (a * b) % c == 0,
            (a * b) / c == a * (b / c),
{
    assert(b == (b / c) * c) by (nonlinear_arith)
        requires b % c == 0, c != 0;
    assert(a * b == (a * (b / c)) * c) by (nonlinear_arith)
        requires b == (b / c) * c;
    assert(((a * (b / c)) * c) % c == 0) by (nonlinear_arith)
        requires c != 0;
    assert((a * b) / c == a * (b / c)) by (nonlinear_arith)
        requires c != 0, a * b == (a * (b / c)) * c;
}
}
