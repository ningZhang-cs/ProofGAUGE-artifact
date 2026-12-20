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
    let m = sub(1usize << n, 1) << o;
    reveal(is_bit_set);
    assert forall|j: usize| j < 64 implies
        is_bit_set(m, j) == (o <= j && j < o + n) by {
        assert((sub(1usize << n, 1) << o) & (1usize << j) == (1usize << j)
            <==> (o <= j && j < o + n)) by (bit_vector)
            requires n < 64, o <= 64 - n, j < 64;
    }
    assert forall|j: usize| j < 64 implies
        is_bit_set(m | 1usize, j) == (j == 0 || o <= j && j < o + n) by {
        assert(is_bit_set(m, j) == (o <= j && j < o + n));
        assert(((m | 1usize) & (1usize << j) == (1usize << j))
            <==> (j == 0 || (m & (1usize << j) == (1usize << j)))) by (bit_vector)
            requires j < 64;
    }
}

fn make_commit_mask(n: usize, o: usize) -> (m: usize)
    requires n < 64, o <= 64 - n,
    ensures forall|j: usize| j < 64 ==> (is_bit_set(m, j) <==> j == 0 || o <= j < o + n),
{
    proof {
        assert(1usize << n > 0) by (bit_vector) requires n < 64;
    }
    let field = if o == 64 { 0usize } else { ((1usize << n) - 1) << o };
    let result = field | 1usize;
    proof {
        if o == 64 {
            assert(n == 0);
            assert((sub(1usize << n, 1) << o) == 0) by (bit_vector)
                requires n == 0, o == 64;
        }
        assert(field == (sub(1usize << n, 1) << o));
        lemma_bitmask_to_is_bit_set(n, o);
    }
    result
}
}
