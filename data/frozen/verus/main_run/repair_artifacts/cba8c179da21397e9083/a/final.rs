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

proof fn lemma_obtain_bit_index_2(a: usize) -> (result: Option<usize>)
    ensures
        result.is_None() <==> a == !0usize,
        result.is_Some() ==> result.unwrap() < 64,
        result.is_Some() ==> !is_bit_set(a, result.unwrap()),
{
    if a == !0usize {
        None
    } else {
        assert(!a != 0) by (bit_vector)
            requires a != !0usize;
        let b = lemma_obtain_bit_index_1(!a);
        reveal(is_bit_set);
        assert((!a & (1usize << b)) == (1usize << b));
        assert((a & (1usize << b)) != (1usize << b)) by (bit_vector)
            requires b < 64, (!a & (1usize << b)) == (1usize << b);
        Some(b)
    }
}

}
