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

proof fn bitand_with_mask_gives_rounding_proof(x: usize, y: usize)
    requires y != 0, y & sub(y, 1) == 0,
    ensures x & !sub(y, 1) == (x / y) * y,
    decreases y,
{
    if y == 1 {
        assert(x & !sub(y, 1) == x) by (bit_vector) requires y == 1;
    } else {
        assert(y % 2 == 0 && y / 2 != 0) by (bit_vector)
            requires y != 0, y != 1, y & sub(y, 1) == 0;
        let a = x / 2;
        let b = y / 2;
        assert(b & sub(b, 1) == 0) by (bit_vector)
            requires y != 0, y != 1, y & sub(y, 1) == 0, b == y / 2;
        bitand_with_mask_gives_rounding_proof(a, b);
        assert(x & !sub(y, 1) == 2 * (a & !sub(b, 1))) by (bit_vector)
            requires y != 0, y != 1, y & sub(y, 1) == 0, a == x / 2, b == y / 2;
        assert(y as int == 2 * b as int) by (nonlinear_arith)
            requires y % 2 == 0, b == y / 2;
        assert(x as int == 2 * a as int || x as int == 2 * a as int + 1) by (nonlinear_arith)
            requires a == x / 2;
        if x % 2 == 0 {
            assert(x as int == 2 * a as int) by (nonlinear_arith) requires a == x / 2, x % 2 == 0;
            two_mul_with_bit0(a as int, b as int);
        } else {
            assert(x as int == 2 * a as int + 1) by (nonlinear_arith) requires a == x / 2, x % 2 != 0;
            two_mul_with_bit1(a as int, b as int);
        }
        assert((x / y) * y == 2 * ((a / b) * b)) by (nonlinear_arith)
            requires x / y == a / b, y as int == 2 * b as int;
    }
}

fn bitand_with_mask_gives_rounding(x: usize, y: usize) -> (rounded: usize)
    requires y != 0, y & sub(y, 1) == 0,
    ensures rounded == (x / y) * y,
{
    proof { bitand_with_mask_gives_rounding_proof(x, y); }
    x & !sub(y, 1)
}

}
