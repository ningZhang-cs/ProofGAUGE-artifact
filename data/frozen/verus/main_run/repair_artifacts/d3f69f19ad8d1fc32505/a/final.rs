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
{
    find_bit(a, b, hi)
}

proof fn find_bit(a: u64, b: u64, hi: u64) -> (i: u64)
    requires a & b != b, hi <= 64, a >> hi == 0, b >> hi == 0,
    ensures i < hi, !is_bit_set!(a, i), is_bit_set!(b, i),
        forall|k: u64| k < i ==> is_bit_set!(a, k) || !is_bit_set!(b, k),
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
        assert forall|k: u64| k < i implies is_bit_set!(a, k) || !is_bit_set!(b, k) by {
            if k > 0 {
                let p = (k - 1) as u64;
                assert(p < j);
                assert(is_bit_set!(aa, p) || !is_bit_set!(bb, p));
                assert(is_bit_set!(a, k) || !is_bit_set!(b, k)) by (bit_vector)
                    requires k > 0, k < i, i == j + 1, j < h, h < 64,
                        p == k - 1, aa == a >> 1, bb == b >> 1,
                        is_bit_set!(aa, p) || !is_bit_set!(bb, p);
            }
        }
        i
    }
}

}
