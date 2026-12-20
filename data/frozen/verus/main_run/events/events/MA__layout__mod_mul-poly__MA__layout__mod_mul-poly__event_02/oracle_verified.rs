use vstd::prelude::*;


fn main() {}

verus! {

pub fn mod_mul(a: u32, b: u32, c: u32) -> (product: u64)
    requires c > 0, b % c == 0
    ensures product as int == (a as int) * (b as int),
            (product as int) % (c as int) == 0,
{
    proof {
        assert((a as int) * (b as int) <= u64::MAX) by (nonlinear_arith)
            requires 0 <= a as int <= u32::MAX, 0 <= b as int <= u32::MAX;
        let ai = a as int;
        let bi = b as int;
        let ci = c as int;
        assert(bi == (bi / ci) * ci) by (nonlinear_arith)
            requires bi % ci == 0, ci != 0;
        assert(ai * bi == (ai * (bi / ci)) * ci) by (nonlinear_arith)
            requires bi == (bi / ci) * ci;
        assert(((ai * (bi / ci)) * ci) % ci == 0) by (nonlinear_arith)
            requires ci != 0;
    }
    let product = (a as u64) * (b as u64);
    product
}
}
