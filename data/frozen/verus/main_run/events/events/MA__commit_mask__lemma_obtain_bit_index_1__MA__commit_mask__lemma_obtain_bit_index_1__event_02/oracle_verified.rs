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

#[verifier::external_body]
proof fn lemma_obtain_bit_index_1_aux(a: u64, hi: u64) -> (i: u64)
    requires
        a != 0,
        hi <= 64,
        a >> hi == 0,
    ensures
        i < hi,
        is_bit_set!(a, i),
{
    unimplemented!()
}

proof fn lemma_bit_witness(a: usize) -> (b: usize)
    requires a != 0
    ensures b < 64, is_bit_set(a, b)
{
    if a & (1usize << 63) != 0 {
        reveal(is_bit_set);
        assert(a & (1usize << 63) == (1usize << 63)) by (bit_vector)
            requires a & (1usize << 63) != 0;
        return 63;
    }
    assert((a as u64) >> 63 == 0) by (bit_vector)
        requires a & (1usize << 63) == 0;
    let i = lemma_obtain_bit_index_1_aux(a as u64, 63);
    reveal(is_bit_set);
    assert(a & (1usize << (i as usize)) == (1usize << (i as usize))) by (bit_vector)
        requires i < 64, (a as u64) & (1u64 << i) == (1u64 << i);
    i as usize
}

fn lemma_obtain_bit_index_1(a: usize) -> (b: usize)
    requires a != 0
    ensures b < 64, is_bit_set(a, b),
        forall |j: usize| j < b ==> !is_bit_set(a, j)
{
    proof { let w = lemma_bit_witness(a); assert(exists |j: usize| j < 64 && is_bit_set(a, j)); }
    let mut i: usize = 0;
    loop
        invariant
            i < 64,
            exists |j: usize| i <= j && j < 64 && is_bit_set(a, j),
            forall |j: usize| j < i ==> !is_bit_set(a, j),
        decreases 64 - i
    {
        if a & (1usize << i) != 0 {
            proof {
                reveal(is_bit_set);
                assert(a & (1usize << i) == (1usize << i)) by (bit_vector)
                    requires i < 64, a & (1usize << i) != 0;
            }
            return i;
        }
        proof {
            reveal(is_bit_set);
            assert(a & (1usize << i) != (1usize << i)) by (bit_vector)
                requires i < 64, a & (1usize << i) == 0;
            assert(!is_bit_set(a, i));
            let j = choose |j: usize| i <= j && j < 64 && is_bit_set(a, j);
            assert(i < j);
        }
        i = i + 1;
    }
}

}
