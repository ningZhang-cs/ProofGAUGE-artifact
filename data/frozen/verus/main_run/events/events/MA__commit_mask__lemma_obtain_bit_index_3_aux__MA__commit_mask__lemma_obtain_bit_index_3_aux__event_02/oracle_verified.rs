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

proof fn lemma_find_witness(a: u64, b: u64, hi: u64) -> (i: u64)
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
        let k = lemma_find_witness(a >> 1, b >> 1, (hi - 1) as u64);
        let i = (k + 1) as u64;
        assert(!is_bit_set!(a, i) && is_bit_set!(b, i)) by (bit_vector)
            requires !is_bit_set!(a >> 1, k), is_bit_set!(b >> 1, k),
                     k < hi - 1, hi <= 64, i == k + 1;
        i
    }
}


fn lemma_obtain_bit_index_3_aux(a: u64, b: u64, hi: u64) -> (i: u64)
    requires
        a & b != b,
        hi <= 64,
        a >> hi == 0,
        b >> hi == 0,
    ensures
        i < hi,
        !is_bit_set!(a, i),
        is_bit_set!(b, i),
{
    let ghost witness = lemma_find_witness(a, b, hi);
    let mut i: u64 = 0;
    while i < hi && (is_bit_set!(a, i) || !is_bit_set!(b, i))
        invariant
            i <= hi, hi <= 64, witness < hi,
            !is_bit_set!(a, witness), is_bit_set!(b, witness),
            forall|j: u64| j < i ==> is_bit_set!(a, j) || !is_bit_set!(b, j),
        decreases hi - i,
    {
        i = i + 1;
    }
    i
}

}
