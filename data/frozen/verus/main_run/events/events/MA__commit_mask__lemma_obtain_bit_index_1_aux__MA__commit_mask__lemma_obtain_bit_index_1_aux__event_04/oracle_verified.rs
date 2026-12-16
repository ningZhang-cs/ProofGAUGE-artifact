use vstd::prelude::*;

fn main() {}

verus! {

// A bit is represented by the low bit of the value shifted to its position.
#[verifier::opaque]
spec fn is_bit_set(a: u64, b: u64) -> bool {
    (a >> b) & 1u64 == 1u64
}

proof fn lemma_obtain_bit_index_1_aux(a: u64, hi: u64) -> (i: u64)
    requires
        a != 0,
        hi <= 64,
        a >> hi == 0,
    ensures
        i < hi,
        is_bit_set(a, i),
    decreases hi,
{
    assert(hi > 0) by {
        if hi == 0 {
            assert(a >> hi == a) by (bit_vector) requires hi == 0;
        }
    }
    let j: u64 = (hi - 1) as u64;
    if (a >> j) & 1u64 == 1u64 {
        reveal(is_bit_set);
        j
    } else {
        assert(a >> j == 0) by (bit_vector)
            requires a >> hi == 0, hi <= 64, hi > 0, j == hi - 1,
                (a >> j) & 1u64 != 1u64;
        lemma_obtain_bit_index_1_aux(a, j)
    }
}

}
