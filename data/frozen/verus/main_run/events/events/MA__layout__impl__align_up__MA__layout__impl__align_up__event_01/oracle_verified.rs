use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;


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
        let n = (x + y - 1) as int;
        let d = y as int;
        lemma_fundamental_div_mod(n, d);
        lemma_mod_bound(n, d);
        assert(d * (n / d) == (n / d) * d) by (nonlinear_arith);
        assert(x <= (n / d) * d <= n);
        mul_mod_right(n / d, d);
        lemma_fundamental_div_mod((n / d) * d, d);
        assert(d * (((n / d) * d) / d) == (((n / d) * d) / d) * d) by (nonlinear_arith);
        if x % y == 0 {
            lemma_fundamental_div_mod(x as int, d);
            assert(d * ((x as int) / d) == x as int);
            assert((n / d) * d == x as int) by (nonlinear_arith)
                requires d > 0, x as int <= (n / d) * d < x as int + d,
                    d * ((x as int) / d) == x as int;
        }
    }

    if ((y & mask) == 0) { // power of two?
        proof { bitand_with_mask_gives_rounding((x + mask) as usize, y); }
        let res = (x + mask) & !mask;
        res
    } else {
        let res = ((x + mask) / y) * y;
        res
    }
}

}
