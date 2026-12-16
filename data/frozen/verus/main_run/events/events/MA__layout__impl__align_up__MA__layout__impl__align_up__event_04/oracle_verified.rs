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

proof fn remainder_rounding(x: int, y: int)
    requires x >= 0, y > 0,
    ensures x + (if x % y == 0 { 0 } else { y - x % y })
        == ((x + y - 1) / y) * y,
{
    let n = x + y - 1;
    let r = x % y;
    lemma_fundamental_div_mod(x, y);
    lemma_mod_bound(x, y);
    lemma_fundamental_div_mod(n, y);
    lemma_mod_bound(n, y);
    assert(y * (x / y) == (x / y) * y) by (nonlinear_arith);
    assert(y * (n / y) == (n / y) * y) by (nonlinear_arith);
    if r == 0 {
        assert((n / y) * y == x) by (nonlinear_arith)
            requires y > 0, 0 <= n % y < y,
                n == y * (n / y) + n % y,
                x == y * (x / y), n == x + y - 1;
    } else {
        assert((n / y) * y == x + y - r) by (nonlinear_arith)
            requires y > 0, 0 < r < y, 0 <= n % y < y,
                n == y * (n / y) + n % y,
                x == y * (x / y) + r, n == x + y - 1;
    }
}

pub open spec fn align_up_spec(x: int, y: int) -> int {
    x + (if x % y == 0 { 0 } else { y - x % y })
}

pub fn align_up(x: usize, y: usize) -> (res: usize)
    requires y != 0,
        x + y - 1 <= usize::MAX,
    ensures
        res == align_up_spec(x as int, y as int),
        x <= res <= x + y - 1,
        res % y == 0,
        (res / y * y) == res,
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
        remainder_rounding(x as int, d);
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
