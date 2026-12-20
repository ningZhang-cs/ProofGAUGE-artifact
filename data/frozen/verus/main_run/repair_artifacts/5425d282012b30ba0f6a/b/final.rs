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
    reveal(is_bit_set);
    if n == 64 {
        assert(o == 0);
        assert forall|j: usize| o <= j < o + n implies is_bit_set(usize::MAX, j) by {
            assert(usize::MAX & (1usize << j) == (1usize << j)) by (bit_vector);
        }
    } else {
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
    }
}
}
