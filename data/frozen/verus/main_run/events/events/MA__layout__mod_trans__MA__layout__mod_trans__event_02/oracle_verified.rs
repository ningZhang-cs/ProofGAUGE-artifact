use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;


fn main() {}

verus! {

pub proof fn mod_trans(a: int, b: int, c: int)
    requires b != 0, c != 0, a % b == 0, b % c == 0,
    ensures a % c == 0, (a + b) % c == 0
{
    lemma_fundamental_div_mod(a, b);
    lemma_fundamental_div_mod(b, c);
    assert(a == b * (a / b));
    assert(b == c * (b / c));
    assert(a == c * ((a / b) * (b / c))) by (nonlinear_arith)
        requires a == b * (a / b), b == c * (b / c);
    assert(a % c == 0) by (nonlinear_arith)
        requires c != 0, a == c * ((a / b) * (b / c));
    assert(a + b == c * (((a / b) * (b / c)) + (b / c))) by (nonlinear_arith)
        requires a == c * ((a / b) * (b / c)), b == c * (b / c);
    assert((a + b) % c == 0) by (nonlinear_arith)
        requires c != 0, a + b == c * (((a / b) * (b / c)) + (b / c));
}

// Use chained alignment to skip the remainder of the combined offset.
pub fn combined_remainder(a: u64, b: u64, c: u64) -> (r: u64)
    requires b > 0, c > 0, (a as int) + (b as int) <= u64::MAX,
    ensures r as int == ((a as int) + (b as int)) % (c as int)
{
    if a % b == 0 && b % c == 0 {
        proof { mod_trans(a as int, b as int, c as int); }
        0
    } else {
        (a + b) % c
    }
}

}
