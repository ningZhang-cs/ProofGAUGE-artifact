use vstd::prelude::*;


fn main() {}

verus! {

global size_of usize == 8;

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}

	#[verifier::external_body]
proof fn lemma_obtain_bit_index_1(a: usize) -> (b: usize)
    requires a != 0
    ensures
        b < 64,
        is_bit_set(a, b)
	{
		unimplemented!()
	}

proof fn lemma_obtain_bit_index_2(a: usize) -> (b: usize)
    requires a != !0usize
    ensures
        b < 64,
        !is_bit_set(a, b),
        a & 1usize == 0 ==> b == 0,
{
    reveal(is_bit_set);
    if a & 1usize == 0 {
        assert((a & (1usize << 0)) != (1usize << 0)) by (bit_vector)
            requires a & 1usize == 0;
        0
    } else {
        assert(!a != 0) by (bit_vector)
            requires a != !0usize;
        let b = lemma_obtain_bit_index_1(!a);
        assert((!a & (1usize << b)) == (1usize << b));
        assert((a & (1usize << b)) != (1usize << b)) by (bit_vector)
            requires b < 64, (!a & (1usize << b)) == (1usize << b);
        b
    }
}

}
