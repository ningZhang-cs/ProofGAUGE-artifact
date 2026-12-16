use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound, lemma_div_by_multiple};


fn main () {}

verus! {

	#[verifier::external_body]
proof fn bitand_with_mask_gives_rounding(x: usize, y: usize)
    requires y != 0, y & sub(y, 1) == 0,
    ensures x & !sub(y, 1) == (x / y) * y,
    decreases y,
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn mul_mod_right(a: int, b: int)
    requires b != 0,
    ensures (a * b) % b == 0,
	{
		unimplemented!()
	}

pub fn align_down(x: usize, y: usize) -> (res: usize)
    ensures
        y == 0 ==> res == x,
        y != 0 ==> {
            &&& res == (x as int / y as int) * y
            &&& res <= x < res + y
            &&& res % y == 0
            &&& (res / y * y) == res
        },
{
    if y == 0 { return x; }
    let mask = y - 1;

    proof {
        lemma_fundamental_div_mod(x as int, y as int);
        lemma_mod_bound(x as int, y as int);
        assert((y as int) * ((x as int) / (y as int)) == ((x as int) / (y as int)) * (y as int)) by (nonlinear_arith);
        assert(0 <= ((x as int) / (y as int)) * (y as int) <= x as int);
        assert((x as int) < ((x as int) / (y as int)) * (y as int) + y as int);
        mul_mod_right((x as int) / (y as int), y as int);
        lemma_div_by_multiple((x as int) / (y as int), y as int);
    }

    if ((y & mask) == 0) { // power of two?
        let res = x & !mask;
        proof { bitand_with_mask_gives_rounding(x, y); }
        res
    } else {
        let res = (x / y) * y;
        res
    }
}

}
