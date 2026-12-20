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
        let n = (x + mask) as int;
        let d = y as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
        vstd::arithmetic::div_mod::lemma_mod_bound(n, d);
        let a = x as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, d);
        vstd::arithmetic::div_mod::lemma_mod_bound(a, d);
        let r = a % d;
        if r == 0 {
            assert(n % d == d - 1 && n / d == a / d) by (nonlinear_arith)
                requires d > 0, n == a + d - 1, r == 0,
                    a == d * (a / d) + r,
                    n == d * (n / d) + n % d,
                    0 <= n % d < d;
        } else {
            assert(n % d == r - 1 && n / d == a / d + 1) by (nonlinear_arith)
                requires d > 0, n == a + d - 1, 0 < r < d,
                    a == d * (a / d) + r,
                    n == d * (n / d) + n % d,
                    0 <= n % d < d;
        }
        assert((n / d) * d == align_up_spec(a, d)) by (nonlinear_arith)
            requires d > 0, a == d * (a / d) + r,
                (r == 0 ==> n / d == a / d),
                (r != 0 ==> n / d == a / d + 1),
                align_up_spec(a, d) == a + (if r == 0 { 0 } else { d - r });
        assert(d * (n / d) == (n / d) * d) by (nonlinear_arith);
        assert(0 <= n / d);
        assert(0 <= (n / d) * d) by (nonlinear_arith)
            requires 0 <= n / d, 0 < d;
        assert(x as int <= (n / d) * d <= n);
        mul_mod_right(n / d, d);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((n / d) * d, d);
        assert(d * (((n / d) * d) / d) == (((n / d) * d) / d) * d) by (nonlinear_arith);
    }

    if ((y & mask) == 0) { // power of two?
        let res = (x + mask) & !mask;
        proof {
            bitand_with_mask_gives_rounding((x + mask) as usize, y);
        }
        res
    } else {
        let res = ((x + mask) / y) * y;
        res
    }
}

}
