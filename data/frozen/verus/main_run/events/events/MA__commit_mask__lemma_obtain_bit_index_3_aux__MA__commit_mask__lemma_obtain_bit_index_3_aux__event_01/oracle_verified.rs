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
        forall|j: u64| j < i ==> is_bit_set!(a, j) || !is_bit_set!(b, j),
    decreases hi,
{
    if hi == 0 {
        assert(a & b == b) by (bit_vector)
            requires a >> hi == 0, b >> hi == 0, hi == 0;
        0
    } else if !is_bit_set!(a, 0) && is_bit_set!(b, 0) {
        0
    } else {
        assert((a >> 1) & (b >> 1) != (b >> 1)) by (bit_vector)
            requires a & b != b, !(!is_bit_set!(a, 0) && is_bit_set!(b, 0));
        assert((a >> 1) >> ((hi - 1) as u64) == 0 && (b >> 1) >> ((hi - 1) as u64) == 0) by (bit_vector)
            requires a >> hi == 0, b >> hi == 0, hi <= 64, hi > 0;
        let k = lemma_obtain_bit_index_3_aux(a >> 1, b >> 1, (hi - 1) as u64);
        let i = (k + 1) as u64;
        assert(!is_bit_set!(a, i) && is_bit_set!(b, i)) by (bit_vector)
            requires !is_bit_set!(a >> 1, k), is_bit_set!(b >> 1, k),
                     k < hi - 1, hi <= 64, i == k + 1;
        assert forall|j: u64| j < i implies is_bit_set!(a, j) || !is_bit_set!(b, j) by {
            if j > 0 {
                let t = (j - 1) as u64;
                assert(t < k);
                assert(is_bit_set!(a >> 1, t) || !is_bit_set!(b >> 1, t));
                assert(is_bit_set!(a, j) || !is_bit_set!(b, j)) by (bit_vector)
                    requires is_bit_set!(a >> 1, t) || !is_bit_set!(b >> 1, t),
                             j > 0, j < i, i == k + 1, k < hi - 1, hi <= 64, t == j - 1;
            }
        }
        i
    }
}

}
