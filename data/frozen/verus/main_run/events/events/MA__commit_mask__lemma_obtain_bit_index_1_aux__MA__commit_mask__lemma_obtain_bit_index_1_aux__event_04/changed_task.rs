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
{
    proof_from_false() // TODO: replace with appropriate return value
}

}
