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

#[verifier::opaque]
spec fn missing_bit(a: u64, b: u64, i: u64) -> bool {
    ((b & !a) >> i) & 1 == 1
}

proof fn lemma_obtain_bit_index_3_aux(a: u64, b: u64, hi: u64) -> (i: u64)
    requires
        a & b != b,
        hi <= 64,
        a >> hi == 0,
        b >> hi == 0,
    ensures
        i < hi,
        missing_bit(a, b, i),
{
    let i = find_bit(a, b, hi);
    reveal(missing_bit);
    assert(((b & !a) >> i) & 1 == 1) by (bit_vector)
        requires i < 64, !is_bit_set!(a, i), is_bit_set!(b, i);
    i
}

proof fn find_bit(a: u64, b: u64, hi: u64) -> (i: u64)
    requires a & b != b, hi <= 64, a >> hi == 0, b >> hi == 0,
    ensures i < hi, !is_bit_set!(a, i), is_bit_set!(b, i),
    decreases hi,
{
    assert(hi > 0) by (bit_vector)
        requires a & b != b, b >> hi == 0;
    if !is_bit_set!(a, 0) && is_bit_set!(b, 0) {
        0
    } else {
        let aa = a >> 1;
        let bb = b >> 1;
        let h = (hi - 1) as u64;
        assert(aa & bb != bb) by (bit_vector)
            requires a & b != b, !(!is_bit_set!(a, 0) && is_bit_set!(b, 0)),
                aa == a >> 1, bb == b >> 1;
        assert(aa >> h == 0 && bb >> h == 0) by (bit_vector)
            requires hi > 0, hi <= 64, h == hi - 1,
                a >> hi == 0, b >> hi == 0, aa == a >> 1, bb == b >> 1;
        let j = find_bit(aa, bb, h);
        let i = (j + 1) as u64;
        assert(!is_bit_set!(a, i) && is_bit_set!(b, i)) by (bit_vector)
            requires j < h, h < 64, i == j + 1,
                aa == a >> 1, bb == b >> 1,
                !is_bit_set!(aa, j), is_bit_set!(bb, j);
        i
    }
}

}
