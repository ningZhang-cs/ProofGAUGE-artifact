use vstd::prelude::*;


fn main() {}

verus! {

pub proof fn mod_mul(a: int, b: int, c: int)
    requires c != 0, a % c == 0 || b % c == 0
    ensures (a * b) % c == 0,
{
    let m = if c > 0 { c } else { -c };
    if a % c == 0 {
        assert(a % m == a % c) by (nonlinear_arith)
            requires c != 0, m == if c > 0 { c } else { -c };
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(b, a, m);
        assert(a * b == b * a) by (nonlinear_arith);
    } else {
        assert(b % m == b % c) by (nonlinear_arith)
            requires c != 0, m == if c > 0 { c } else { -c };
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(a, b, m);
    }
    assert((a * b) % c == (a * b) % m) by (nonlinear_arith)
        requires c != 0, m == if c > 0 { c } else { -c };
    assert(0int % m == 0);
}

}
