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

proof fn rounding_lemma(x: usize, y: usize)
    requires y != 0, y & sub(y, 1) == 0,
    ensures x & !sub(y, 1) == (x / y) * y,
    decreases y,
{
    if y == 1 {
        assert(x & !sub(y, 1) == x) by (bit_vector) requires y == 1;
    } else {
        let a = x / 2;
        let b = y / 2;
        assert(b != 0 && b & sub(b, 1) == 0) by (bit_vector)
            requires y != 0, y & sub(y, 1) == 0, y != 1, b == y / 2, a == x / 2;
        rounding_lemma(a, b);
        assert(y == 2 * b) by (bit_vector)
            requires y != 0, y & sub(y, 1) == 0, y != 1, b == y / 2, a == x / 2;
        assert(x & !sub(y, 1) == 2 * (a & !sub(b, 1))) by (bit_vector)
            requires y != 0, y & sub(y, 1) == 0, y != 1, b == y / 2, a == x / 2;
        two_mul_with_bit0(a as int, b as int);
        two_mul_with_bit1(a as int, b as int);
        assert(x == 2 * a + x % 2) by (nonlinear_arith)
            requires a == x / 2;
        assert(x % 2 == 0 || x % 2 == 1) by (bit_vector);
        assert((x / y) * y == 2 * ((a / b) * b)) by (nonlinear_arith)
            requires x == 2 * a + x % 2, y == 2 * b, x % 2 == 0 || x % 2 == 1,
            (2 * (a as int)) / (2 * (b as int)) == (a as int) / (b as int),
            (2 * (a as int) + 1) / (2 * (b as int)) == (a as int) / (b as int);
    }
}


proof fn bitand_with_mask_gives_rounding(x: usize, mask: usize)
    requires mask < usize::MAX, mask & ((mask + 1) as usize) == 0,
    ensures x & !mask == (x / ((mask + 1) as usize)) * (mask + 1),
{
    let y = (mask + 1) as usize;
    assert(y != 0);
    assert(y & sub(y, 1) == 0 && sub(y, 1) == mask) by (bit_vector)
        requires mask & ((mask + 1) as usize) == 0, y == (mask + 1) as usize;
    rounding_lemma(x, y);
}

}
