use vstd::prelude::*;


fn main() {}

verus! {

global size_of usize == 8;

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    b < 64 && (a >> b) & 1usize == 1usize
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
        !is_bit_set(a, b)
{
    assert(!a != 0) by (bit_vector)
        requires a != !0usize;
    let b = lemma_obtain_bit_index_1(!a);
    reveal(is_bit_set);
    assert(((!a >> b) & 1usize) == 1usize);
    assert(((a >> b) & 1usize) == 0usize) by (bit_vector)
        requires b < 64, ((!a >> b) & 1usize) == 1usize;
    b
}

}
