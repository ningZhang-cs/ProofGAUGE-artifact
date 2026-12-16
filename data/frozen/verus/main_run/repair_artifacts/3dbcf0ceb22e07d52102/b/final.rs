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

pub fn align_down(x: usize, y: usize) -> (out: (usize, usize))
    requires y != 0,
    ensures
        out.0 == (x as int / y as int) * y,
        out.0 <= x < out.0 + y,
        out.0 % y == 0,
        (out.0 / y * y) == out.0,
        out.1 == x % y,
        out.0 + out.1 == x,
{
    proof {
        lemma_fundamental_div_mod(x as int, y as int);
        lemma_mod_bound(x as int, y as int);
        assert((y as int) * ((x as int) / (y as int)) == ((x as int) / (y as int)) * (y as int)) by (nonlinear_arith);
        assert(0 <= ((x as int) / (y as int)) * (y as int) <= x as int);
        assert((x as int) < ((x as int) / (y as int)) * (y as int) + y as int);
        mul_mod_right((x as int) / (y as int), y as int);
        lemma_div_by_multiple((x as int) / (y as int), y as int);
    }
    let offset = x % y;
    let aligned = x - offset;
    (aligned, offset)
}

}
