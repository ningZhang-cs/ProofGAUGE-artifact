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

proof fn lemma_obtain_bit_index_3_aux(a: u64, b: u64, hi: u64) -> (i: u64)
    requires
        a & b != b,
        hi <= 64,
        a >> hi == 0,
        b >> hi == 0,
    ensures
        i < hi,
        !is_bit_set!(a, i),
        is_bit_set!(b, i),
    decreases hi,
{
    if a & 1 == 0 && b & 1 == 1 {
        assert(hi > 0) by (bit_vector)
            requires hi <= 64, a >> hi == 0, b >> hi == 0, b & 1 == 1;
        assert(!is_bit_set!(a, 0u64) && is_bit_set!(b, 0u64)) by (bit_vector)
            requires a & 1 == 0, b & 1 == 1;
        0
    } else {
        assert(hi > 0) by (bit_vector)
            requires hi <= 64, a >> hi == 0, b >> hi == 0, a & b != b;
        assert((a >> 1) & (b >> 1) != (b >> 1)) by (bit_vector)
            requires a & b != b, !(a & 1 == 0 && b & 1 == 1);
        assert((a >> 1) >> ((hi - 1) as u64) == 0 && (b >> 1) >> ((hi - 1) as u64) == 0) by (bit_vector)
            requires hi > 0, hi <= 64, a >> hi == 0, b >> hi == 0;
        let j = lemma_obtain_bit_index_3_aux(a >> 1, b >> 1, (hi - 1) as u64);
        assert(!is_bit_set!(a, (j + 1) as u64) && is_bit_set!(b, (j + 1) as u64)) by (bit_vector)
            requires j < hi - 1, hi <= 64,
                !is_bit_set!(a >> 1, j), is_bit_set!(b >> 1, j);
        (j + 1) as u64
    }
}

}
