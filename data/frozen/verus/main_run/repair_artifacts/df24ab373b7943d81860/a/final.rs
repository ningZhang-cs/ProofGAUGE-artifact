use vstd::prelude::*;


fn main() {}

verus! {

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

proof fn lemma_obtain_bit_index_1_aux(a: u64, hi: u64) -> (i: u64)
    requires
        hi <= 64,
        a >> hi == 0,
    ensures
        a == 0 ==> i == hi,
        a != 0 ==> i < hi && is_bit_set!(a, i),
    decreases hi,
{
    if a == 0 {
        hi
    } else {
        assert(hi > 0) by (bit_vector)
            requires a != 0, a >> hi == 0, hi <= 64;
        let j = (hi - 1) as u64;
        if a >> j == 0 {
            lemma_obtain_bit_index_1_aux(a, j)
        } else {
            assert(is_bit_set!(a, j)) by (bit_vector)
                requires hi <= 64, hi > 0, j == hi - 1,
                    a >> hi == 0, a >> j != 0;
            j
        }
    }
}

}
