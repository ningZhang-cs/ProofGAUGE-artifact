use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_mod_bound};

fn main() {}

verus! {

fn two_mul_with_bit1(x1: u64, y1: u64) -> (q: u64)
    requires y1 != 0,
    ensures q as int == (2 * (x1 as int) + 1) / (2 * (y1 as int))
{
    let q = x1 / y1;
    proof {
        let x = x1 as int;
        let d = y1 as int;
        let r = x % d;
        lemma_fundamental_div_mod(x, d);
        lemma_mod_bound(x, d);
        assert(2 * x + 1 == (x / d) * (2 * d) + (2 * r + 1)) by (nonlinear_arith)
            requires x == d * (x / d) + r;
        lemma_fundamental_div_mod_converse(2 * x + 1, 2 * d, x / d, 2 * r + 1);
    }
    q
}

}
