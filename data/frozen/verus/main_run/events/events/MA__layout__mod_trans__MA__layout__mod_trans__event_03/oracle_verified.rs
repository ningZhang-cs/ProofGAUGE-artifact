use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;



fn main() {}

verus! {

pub proof fn mod_trans(a: int, b: int, c: int)
    requires c != 0,
        if b == 0 { a == 0 } else { a % b == 0 && b % c == 0 },
    ensures a % c == 0
{
    if b == 0 {
        assert(a % c == 0) by (nonlinear_arith) requires a == 0, c != 0;
    } else {
        lemma_fundamental_div_mod(a, b);
        lemma_fundamental_div_mod(b, c);
        assert(a == b * (a / b));
        assert(b == c * (b / c));
        assert(a == c * ((a / b) * (b / c))) by (nonlinear_arith)
            requires a == b * (a / b), b == c * (b / c);
        assert(a % c == 0) by (nonlinear_arith)
            requires c != 0, a == c * ((a / b) * (b / c));
    }
}

}
