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
