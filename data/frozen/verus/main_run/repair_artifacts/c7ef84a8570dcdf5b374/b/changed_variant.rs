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
        let m = (sub(1usize << n, 1) << o) | 1usize;
        &&& forall|j: usize| j < 64 ==> (is_bit_set(m, j) <==> j == 0 || o <= j < o + n)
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
}

fn make_commit_mask(n: usize, o: usize) -> (m: usize)
    requires n < 64, o <= 64 - n,
    ensures forall|j: usize| j < 64 ==> (is_bit_set(m, j) <==> j == 0 || o <= j < o + n),
{
    let field = if o == 64 { 0usize } else { ((1usize << n) - 1) << o };
    let result = field | 1usize;
    proof { lemma_bitmask_to_is_bit_set(n, o); }
    result
}
}
