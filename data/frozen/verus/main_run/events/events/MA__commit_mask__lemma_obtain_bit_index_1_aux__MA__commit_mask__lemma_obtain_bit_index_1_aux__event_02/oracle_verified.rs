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

fn lemma_obtain_bit_index_1_aux(a: u64, hi: u64) -> (i: u64)
    requires
        a != 0,
        hi <= 64,
        a >> hi == 0,
    ensures
        i < hi,
        is_bit_set!(a, i),
{
    let mut cursor = hi;
    loop
        invariant
            cursor <= hi,
            hi <= 64,
            a != 0,
            a >> cursor == 0,
        decreases cursor,
    {
        assert(cursor > 0) by {
            if cursor == 0 {
                assert(a >> cursor == a) by (bit_vector) requires cursor == 0;
            }
        }
        let j = cursor - 1;
        if a & (1u64 << j) == (1u64 << j) {
            return j;
        }
        assert(a >> j == 0) by (bit_vector)
            requires a >> cursor == 0, cursor <= 64, cursor > 0,
                j == cursor - 1, a & (1u64 << j) != (1u64 << j);
        cursor = j;
    }
}

}
