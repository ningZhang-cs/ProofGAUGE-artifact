use vstd::prelude::*;
fn main() {}
verus! {
global size_of usize == 8;
#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}
proof fn lemma_bitmask_to_is_bit_set(n: usize, o: usize)
    requires
        n <= 64,
        o <= 64 - n,
    ensures ({
        let m = if n == 64 { usize::MAX } else { sub(1usize << n, 1) << o };
        &&& forall|j: usize| j < o ==> !is_bit_set(m, j)
        &&& forall|j: usize| o <= j < o + n ==> is_bit_set(m, j)
        &&& forall|j: usize| o + n <= j < 64 ==> !is_bit_set(m, j)
    })
{
    let m = if n == 64 { usize::MAX } else { sub(1usize << n, 1) << o };
    reveal(is_bit_set);
    assert forall|j: usize| j < 64 implies
        is_bit_set(m, j) == (o <= j && j < o + n) by {
        if n == 64 {
            assert(usize::MAX & (1usize << j) == (1usize << j)) by (bit_vector)
                requires j < 64;
        } else {
            assert((sub(1usize << n, 1) << o) & (1usize << j) == (1usize << j)
                <==> (o <= j && j < o + n)) by (bit_vector)
                requires n < 64, o <= 64 - n, j < 64;
        }
    }
}
}
