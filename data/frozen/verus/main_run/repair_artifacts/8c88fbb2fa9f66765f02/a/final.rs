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
        x + (if x % y == 0 { 0 } else { y - x % y }) <= usize::MAX,
    ensures
        res == ((x + y - 1) / y as int) * y,
        x <= res <= x + y - 1,
        res % y == 0,
        (res / y * y) == res,
{
    let rem = x % y;
    let res = if rem == 0 {
        x
    } else {
        x + (y - rem)
    };
    proof {
        let a = x as int;
        let b = y as int;
        let n = a + b - 1;
        lemma_fundamental_div_mod(a, b);
        lemma_fundamental_div_mod(n, b);
        lemma_remainder(a, b);
        lemma_remainder(n, b);
        assert(a == b * (a / b) + a % b);
        assert(a == (a / b) * b + a % b) by (nonlinear_arith)
            requires a == b * (a / b) + a % b;
        assert(n == (n / b) * b + n % b);
        if rem == 0 {
            assert(n / b == a / b) by (nonlinear_arith)
                requires b > 0, a % b == 0, n == a + b - 1,
                    a == (a / b) * b + a % b,
                    n == (n / b) * b + n % b,
                    0 <= n % b < b;
        } else {
            assert(n / b == a / b + 1) by (nonlinear_arith)
                requires b > 0, 0 < a % b < b, n == a + b - 1,
                    a == (a / b) * b + a % b,
                    n == (n / b) * b + n % b,
                    0 <= n % b < b;
        }
        assert(res as int == (n / b) * b) by (nonlinear_arith)
            requires b > 0, a == (a / b) * b + a % b,
                rem as int == a % b,
                (rem == 0 ==> res as int == a && n / b == a / b),
                (rem != 0 ==> res as int == a + b - a % b && n / b == a / b + 1);
        mul_mod_right(n / b, b);
        lemma_div_multiples_vanish(n / b, b);
    }
    res
}

}
