use vstd::prelude::*;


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
        let d = y as int;
        let r = rem as int;
        let n = a + d - 1;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, d);
        vstd::arithmetic::div_mod::lemma_mod_bound(a, d);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
        vstd::arithmetic::div_mod::lemma_mod_bound(n, d);
        let q = a / d;
        let k = n / d;
        assert(a == d * q + r);
        assert(n == d * k + n % d);
        if r == 0 {
            assert(k == q) by (nonlinear_arith)
                requires d > 0, 0 <= n % d < d, a == d * q + r,
                    n == d * k + n % d, n == a + d - 1, r == 0;
        } else {
            assert(k == q + 1) by (nonlinear_arith)
                requires d > 0, 0 <= n % d < d, 0 < r < d, a == d * q + r,
                    n == d * k + n % d, n == a + d - 1;
        }
        let z = if r == 0 { a } else { a + d - r };
        assert(z == k * d) by (nonlinear_arith)
            requires a == d * q + r, r == 0 ==> k == q,
                r != 0 ==> k == q + 1, z == if r == 0 { a } else { a + d - r };
        mul_mod_right(k, d);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(z, d);
        assert(z / d * d == z) by (nonlinear_arith)
            requires z == k * d, (k * d) % d == 0, z == d * (z / d) + z % d;
    }
    if rem == 0 {
        x
    } else {
        x + (y - rem)
    }
}

}
