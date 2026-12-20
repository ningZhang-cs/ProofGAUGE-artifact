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
    proof_from_false() // TODO: replace with appropriate return value
}

}
