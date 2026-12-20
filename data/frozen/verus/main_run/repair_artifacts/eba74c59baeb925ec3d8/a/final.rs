use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_remainder, lemma_div_multiples_vanish, lemma_fundamental_div_mod};


fn main() {}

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

pub fn align_up(x: usize, y: usize) -> (res: usize)
    requires y != 0,
        x + y - 1 <= usize::MAX,
    ensures
        res == ((x + y - 1) / y as int) * y,
        x <= res <= x + y - 1,
        res % y == 0,
        (res / y * y) == res,
        x % y == 0 ==> res == x,
{
    let mask = y - 1;

    proof {
        let n = x as int + y as int - 1;
        lemma_remainder(n, y as int);
        mul_mod_right(n / y as int, y as int);
        lemma_div_multiples_vanish(n / y as int, y as int);
    }

    let res = if ((y & mask) == 0) { // power of two?
        let res = (x + mask) & !mask;
        proof {
            bitand_with_mask_gives_rounding((x + mask) as usize, y);
        }
        res
    } else {
        let res = ((x + mask) / y) * y;
        res
    };
    proof {
        let n = x as int + y as int - 1;
        assert(res as int == (n / y as int) * y as int);
        mul_mod_right(n / y as int, y as int);
        assert(res % y == 0);
        lemma_fundamental_div_mod(res as int, y as int);
        assert((res / y * y) == res);
        if x % y == 0 {
            lemma_remainder(x as int, y as int);
            lemma_fundamental_div_mod(x as int, y as int);
            assert(x as int == (x as int / y as int) * y as int);
            assert(res as int == x as int) by (nonlinear_arith)
                requires
                    y > 0,
                    x as int == (x as int / y as int) * y as int,
                    res as int == (res as int / y as int) * y as int,
                    x <= res,
                    res as int <= x as int + y as int - 1,
                { }
        }
    }
    res
}

}
