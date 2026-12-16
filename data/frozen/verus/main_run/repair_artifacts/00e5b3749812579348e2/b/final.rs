use vstd::prelude::*;


fn main () {}

verus! {

#[verifier::external_body]
proof fn two_mul_with_bit0(x1: int, y1: int)
    requires y1 != 0,
    ensures (2 * x1) / (2 * y1) == x1 / y1
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn two_mul_with_bit1(x1: int, y1: int)
    requires y1 != 0,
    ensures (2 * x1 + 1) / (2 * y1) == x1 / y1
	{
		unimplemented!()
	}

proof fn bitand_with_mask_gives_rounding(x: usize, mask: usize)
    requires mask < usize::MAX, mask & ((mask + 1) as usize) == 0,
    ensures x & !mask == (x / ((mask + 1) as usize)) * (mask + 1),
{
    let y = (mask + 1) as usize;
    assert(y != 0 && sub(y, 1) == mask);
    assert(y & sub(y, 1) == 0) by (bit_vector)
        requires mask & y == 0, sub(y, 1) == mask;
    rounding_helper(x, y);
}

proof fn rounding_helper(x: usize, y: usize)
    requires y != 0, y & sub(y, 1) == 0,
    ensures x & !sub(y, 1) == (x / y) * y,
    decreases y,
{
    if y == 1 {
        assert(x & !sub(y, 1) == x) by (bit_vector)
            requires y == 1;
    } else {
        let a = x >> 1;
        let b = y >> 1;
        assert(b != 0 && b < y && b & sub(b, 1) == 0) by (bit_vector)
            requires y != 0, y != 1, y & sub(y, 1) == 0, b == y >> 1;
        rounding_helper(a, b);
        assert(x & !sub(y, 1) == ((a & !sub(b, 1)) << 1)) by (bit_vector)
            requires y != 0, y != 1, y & sub(y, 1) == 0, a == x >> 1, b == y >> 1;
        assert(y == 2 * b && (x == 2 * a || x == 2 * a + 1)) by (bit_vector)
            requires y != 0, y != 1, y & sub(y, 1) == 0, a == x >> 1, b == y >> 1;
        if x == 2 * a {
            two_mul_with_bit0(a as int, b as int);
        } else {
            two_mul_with_bit1(a as int, b as int);
        }
        assert((x / y) as int == (a / b) as int);
        assert(((a & !sub(b, 1)) << 1) == 2 * (a & !sub(b, 1))) by (bit_vector)
            requires y != 0, y != 1, y & sub(y, 1) == 0, a == x >> 1, b == y >> 1;
        assert((x / y) * y == 2 * ((a / b) * b)) by (nonlinear_arith)
            requires (x / y) as int == (a / b) as int, y == 2 * b;
    }
}

}
