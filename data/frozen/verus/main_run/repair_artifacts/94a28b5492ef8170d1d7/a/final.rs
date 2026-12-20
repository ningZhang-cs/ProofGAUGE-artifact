use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_remainder, lemma_div_multiples_vanish};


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
{
    let rem = x % y;
    proof {
        let a = x as int;
        let b = y as int;
        let n = a + b - 1;
        let q = a / b;
        lemma_remainder(a, b);
        lemma_remainder(n, b);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, b);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, b);
        assert(a == q * b + rem as int);
        assert(n == (n / b) * b + n % b);
        if rem == 0 {
            assert(n == q * b + (b - 1));
            assert(n / b == q) by (nonlinear_arith)
                requires b > 0, 0 <= n % b < b, n == (n / b) * b + n % b,
                         n == q * b + (b - 1);
        } else {
            assert(n == (q + 1) * b + (rem as int - 1)) by (nonlinear_arith)
                requires n == a + b - 1, a == q * b + rem as int;
            assert(n / b == q + 1) by (nonlinear_arith)
                requires b > 0, 0 <= n % b < b, 0 < (rem as int) < b,
                         n == (n / b) * b + n % b,
                         n == (q + 1) * b + (rem as int - 1);
        }
        mul_mod_right(n / b, b);
        lemma_div_multiples_vanish(n / b, b);
    }
    if rem == 0 {
        x
    } else {
        x + (y - rem)
    }
}

}
