use vstd::prelude::*;


fn main() {}


verus! {

global size_of usize == 8;

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    b < 64 && ((a >> b) & 1usize) == 1usize
}

#[allow(unused_macros)]
macro_rules! is_bit_set {
    ($a:expr, $b:expr) => {
        $a & (1u64 << $b) == (1u64 << $b)
    }
}

#[verifier::external_body]
proof fn lemma_obtain_bit_index_1_aux(a: u64, hi: u64) -> (i: u64)
    requires
        a != 0,
        hi <= 64,
        a >> hi == 0,
    ensures
        i < hi,
        is_bit_set!(a, i),
{
    unimplemented!()
}

proof fn lemma_obtain_bit_index_1(a: usize) -> (b: usize)
    requires a != 0
    ensures b < 64, is_bit_set(a, b)
{
    if a & (1usize << 63) != 0 {
        reveal(is_bit_set);
        assert(a & (1usize << 63) == (1usize << 63)) by (bit_vector)
            requires a & (1usize << 63) != 0;
        assert(((a >> 63) & 1usize) == 1usize) by (bit_vector)
            requires a & (1usize << 63) != 0;
        return 63;
    }
    assert((a as u64) >> 63 == 0) by (bit_vector)
        requires a & (1usize << 63) == 0;
    let i = lemma_obtain_bit_index_1_aux(a as u64, 63);
    reveal(is_bit_set);
    assert(a & (1usize << (i as usize)) == (1usize << (i as usize))) by (bit_vector)
        requires i < 64, (a as u64) & (1u64 << i) == (1u64 << i);
    assert(((a >> (i as usize)) & 1usize) == 1usize) by (bit_vector)
        requires i < 64, a & (1usize << (i as usize)) == (1usize << (i as usize));
    i as usize
}

}
