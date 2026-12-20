use vstd::prelude::*;


fn main() {}

verus! {

pub proof fn mod_mul(a: int, b: int, c: int)
    requires b % c == 0, c != 0
    ensures (a * b) % c == 0,
            (a * b) / c == a * (b / c),
{
    if c > 0 {
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(a, b, c);
        vstd::arithmetic::div_mod::lemma_small_mod(0, c as nat);
    } else {
        assert(b % (-c) == 0) by (nonlinear_arith)
            requires b % c == 0, c < 0;
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(a, b, -c);
        vstd::arithmetic::div_mod::lemma_small_mod(0, (-c) as nat);
        assert((a * b) % c == (a * b) % (-c)) by (nonlinear_arith)
            requires c < 0;
    }
    assert(b == c * (b / c)) by (nonlinear_arith)
        requires b % c == 0, c != 0;
    assert(a * b == c * ((a * b) / c)) by (nonlinear_arith)
        requires (a * b) % c == 0, c != 0;
    assert((a * b) / c == a * (b / c)) by (nonlinear_arith)
        requires b == c * (b / c), a * b == c * ((a * b) / c), c != 0;
}

}
