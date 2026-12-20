use vstd::prelude::*;


fn main() {}

verus! {

global size_of usize == 8;

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}

spec fn committed_mask(a: usize, b: usize) -> usize {
    a | (1usize << b)
}

fn commit_bit(a: usize, b: usize) -> (result: usize)
    requires b < 64
    ensures result == committed_mask(a, b)
{
    a | (1usize << b)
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
        committed_mask(a, b) != a,
        a & (1usize << 63) == 0 ==> committed_mask(a, b) & (1usize << 63) != 0,
{
    reveal(is_bit_set);
    let b = if a & (1usize << 63) == 0 {
        assert((a & (1usize << 63)) != (1usize << 63)) by (bit_vector)
            requires a & (1usize << 63) == 0;
        63usize
    } else {
        assert(!a != 0) by (bit_vector)
            requires a != !0usize;
        let b = lemma_obtain_bit_index_1(!a);
        assert((!a & (1usize << b)) == (1usize << b));
        assert((a & (1usize << b)) != (1usize << b)) by (bit_vector)
            requires b < 64, (!a & (1usize << b)) == (1usize << b);
        b
    };
    assert((a | (1usize << b)) != a) by (bit_vector)
        requires b < 64, (a & (1usize << b)) != (1usize << b);
    assert(a & (1usize << 63) == 0 ==> (a | (1usize << b)) & (1usize << 63) != 0) by (bit_vector)
        requires b < 64, a & (1usize << 63) == 0 ==> b == 63;
    b
}

}
