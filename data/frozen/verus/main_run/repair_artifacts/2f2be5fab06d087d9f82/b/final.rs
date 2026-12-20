use vstd::prelude::*;


fn main() {}

verus! {

pub proof fn mod_mul(a: int, b: int, c: int)
    requires b % c == 0, c != 0
    ensures (a * b) % c == 0,
            (a * b) / c == a * (b / c),
{
    let m = if c > 0 { c } else { -c };
    assert(b % m == b % c) by (nonlinear_arith)
        requires c != 0, m == if c > 0 { c } else { -c };
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(a, b, m);
    assert((a * b) % c == (a * b) % m) by (nonlinear_arith)
        requires c != 0, m == if c > 0 { c } else { -c };
    assert(0int % m == 0);
    assert(b == c * (b / c)) by (nonlinear_arith)
        requires b % c == 0, c != 0;
    assert((a * b) / c == a * (b / c)) by (nonlinear_arith)
        requires c != 0, b == c * (b / c), (a * b) % c == 0;
}

}
