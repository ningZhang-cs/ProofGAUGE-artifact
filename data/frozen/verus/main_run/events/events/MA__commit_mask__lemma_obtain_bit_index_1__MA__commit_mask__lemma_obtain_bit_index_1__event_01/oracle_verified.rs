use vstd::prelude::*;


fn main() {}


verus! {

global size_of usize == 8;

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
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

proof fn lemma_obtain_bit_index_1(a: usize, hi: usize) -> (b: usize)
    requires a != 0, hi < 64, a >> hi == 0
    ensures b < hi, is_bit_set(a, b)
{
    assert((a as u64) >> (hi as u64) == 0) by (bit_vector)
        requires hi < 64, a >> hi == 0;
    let i = lemma_obtain_bit_index_1_aux(a as u64, hi as u64);
    reveal(is_bit_set);
    assert(a & (1usize << (i as usize)) == (1usize << (i as usize))) by (bit_vector)
        requires i < hi, hi < 64, (a as u64) & (1u64 << i) == (1u64 << i);
    i as usize
}

}
