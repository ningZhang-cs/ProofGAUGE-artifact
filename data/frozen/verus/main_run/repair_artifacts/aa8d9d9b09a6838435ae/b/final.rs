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
        let m = sub(1usize << n, 1) << o;
        &&& forall|j: usize| j < o ==> !is_bit_set(m, j)
        &&& forall|j: usize| o <= j < o + n ==> is_bit_set(m, j)
        &&& forall|j: usize| o + n <= j < 64 ==> !is_bit_set(m, j)
        &&& (m == 0 <==> n == 0)
    })
{
    reveal(is_bit_set);
    let m = sub(1usize << n, 1) << o;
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
    if n == 0 {
        assert(sub(1usize << n, 1) << o == 0) by (bit_vector)
            requires n == 0;
    } else {
        assert(o < 64);
        assert(is_bit_set(m, o));
        assert(1usize << o != 0) by (bit_vector)
            requires o < 64;
        assert(m & (1usize << o) == (1usize << o));
        assert(m != 0) by (bit_vector)
            requires m & (1usize << o) == (1usize << o), o < 64;
    }
}
}
