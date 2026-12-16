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
        n < 64,
        o <= 64 - n,
    ensures ({
        let m = if n == 0 { 0usize } else { (usize::MAX >> (64 - n)) << o };
        &&& forall|j: usize| j < o ==> !is_bit_set(m, j)
        &&& forall|j: usize| o <= j < o + n ==> is_bit_set(m, j)
        &&& forall|j: usize| o + n <= j < 64 ==> !is_bit_set(m, j)
    })
{
    reveal(is_bit_set);
    let m = sub(1usize << n, 1) << o;
    if n == 0 {
        assert((sub(1usize << n, 1) << o) == 0usize) by (bit_vector)
            requires n == 0, o <= 64;
    } else {
        assert((sub(1usize << n, 1) << o) == (usize::MAX >> ((64 - n) as usize)) << o) by (bit_vector)
            requires 0 < n < 64, o <= 64 - n;
    }
    assert forall|j: usize| j < o implies !is_bit_set(m, j) by {
        assert(j < 64);
        assert((sub(1usize << n, 1) << o) & (1usize << j) != (1usize << j)) by (bit_vector)
            requires n < 64, o <= 64, j < o, j < 64;
    }
    assert forall|j: usize| o <= j < o + n implies is_bit_set(m, j) by {
        assert(j < 64);
        assert((sub(1usize << n, 1) << o) & (1usize << j) == (1usize << j)) by (bit_vector)
            requires n < 64, o <= 64 - n, o <= j, j < o + n, j < 64;
    }
    assert forall|j: usize| o + n <= j < 64 implies !is_bit_set(m, j) by {
        assert((sub(1usize << n, 1) << o) & (1usize << j) != (1usize << j)) by (bit_vector)
            requires n < 64, o <= 64 - n, o + n <= j, j < 64;
    }
}
}
