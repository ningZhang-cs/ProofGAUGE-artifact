use vstd::prelude::*;


fn main() {}

verus! {

pub proof fn mod_mul(a: int, b: int, c: int)
    requires c != 0, a % c == 0 || b % c == 0
    ensures (a * b) % c == 0,
{
    let (x, y) = if b % c == 0 { (a, b) } else { (b, a) };
    assert(y % c == 0);
    assert(a * b == b * a) by (nonlinear_arith);
    assert(x * y == a * b);
    if c > 0 {
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(x, y, c);
        vstd::arithmetic::div_mod::lemma_small_mod(0, c as nat);
    } else {
        assert(y % (-c) == 0) by (nonlinear_arith)
            requires y % c == 0, c < 0;
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(x, y, -c);
        vstd::arithmetic::div_mod::lemma_small_mod(0, (-c) as nat);
        assert((x * y) % c == (x * y) % (-c)) by (nonlinear_arith)
            requires c < 0;
    }
}

}
