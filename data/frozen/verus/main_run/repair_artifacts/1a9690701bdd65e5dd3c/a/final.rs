use vstd::prelude::*;


fn main() {}

verus! {

pub fn mod_mul(a: u32, b: u32, c: u32) -> (product: u64)
    requires c > 0, b % c == 0
    ensures product as int == (a as int) * (b as int),
            (product as int) % (c as int) == 0,
{
    assert((a as int) * (b as int) <= u64::MAX) by (nonlinear_arith)
        requires 0 <= a as int <= u32::MAX, 0 <= b as int <= u32::MAX;
    let product = (a as u64) * (b as u64);
    proof {
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(a as int, b as int, c as int);
        vstd::arithmetic::div_mod::lemma_small_mod(0, c as nat);
    }
    product
}
}
