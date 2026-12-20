use vstd::prelude::*;


fn main() {}

verus! {

global size_of usize == 8;

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}

proof fn lemma_is_bit_set()
    ensures
        forall|j: usize| j < 64 ==> !(#[trigger] is_bit_set(0, j)),
        forall|j: usize| is_bit_set(!0usize, j),
        forall|a: usize, b: usize, j: usize| #[trigger] is_bit_set(a | b, j)  <==> is_bit_set(a, j) || is_bit_set(b, j),
        forall|a: usize, b: usize, j: usize| j < 64 ==> (#[trigger] is_bit_set(a & !b, j) <==> is_bit_set(a, j) && !is_bit_set(b, j)),
        forall|a: usize, b: usize, j: usize| #[trigger] is_bit_set(a & b, j)  <==> is_bit_set(a, j) && is_bit_set(b, j),
        forall|a: usize, b: usize, j: usize| j < 64 ==> (#[trigger] is_bit_set(a ^ b, j) <==> (is_bit_set(a, j) != is_bit_set(b, j))),
        // Implied by previous properties, possibly too aggressive trigger
        forall|a: usize, b: usize, j: usize| j < 64 ==> (a & b == 0) ==> !(#[trigger] is_bit_set(a, j) && #[trigger] is_bit_set(b, j)),
{
    reveal(is_bit_set);
    assert forall|j: usize| j < 64 implies !is_bit_set(0, j) by {
        assert(0usize & (1usize << j) != (1usize << j)) by (bit_vector)
            requires j < 64;
    }
    assert forall|j: usize| is_bit_set(!0usize, j) by {
        assert(!0usize & (1usize << j) == (1usize << j)) by (bit_vector);
    }
    assert forall|a: usize, b: usize, j: usize| is_bit_set(a | b, j) <==> is_bit_set(a, j) || is_bit_set(b, j) by {
        assert(((a | b) & (1usize << j) == (1usize << j)) <==> (a & (1usize << j) == (1usize << j) || b & (1usize << j) == (1usize << j))) by (bit_vector);
    }
    assert forall|a: usize, b: usize, j: usize| j < 64 implies (is_bit_set(a & !b, j) <==> is_bit_set(a, j) && !is_bit_set(b, j)) by {
        assert((((a & !b) & (1usize << j)) == (1usize << j)) <==> (a & (1usize << j) == (1usize << j) && b & (1usize << j) != (1usize << j))) by (bit_vector)
            requires j < 64;
    }
    assert forall|a: usize, b: usize, j: usize| is_bit_set(a & b, j) <==> is_bit_set(a, j) && is_bit_set(b, j) by {
        assert((((a & b) & (1usize << j)) == (1usize << j)) <==> (a & (1usize << j) == (1usize << j) && b & (1usize << j) == (1usize << j))) by (bit_vector);
    }
    assert forall|a: usize, b: usize, j: usize| j < 64 implies (is_bit_set(a ^ b, j) <==> (is_bit_set(a, j) != is_bit_set(b, j))) by {
        assert((((a ^ b) & (1usize << j)) == (1usize << j)) <==> ((a & (1usize << j) == (1usize << j)) != (b & (1usize << j) == (1usize << j)))) by (bit_vector)
            requires j < 64;
    }
    assert forall|a: usize, b: usize, j: usize| j < 64 && a & b == 0 implies !(is_bit_set(a, j) && is_bit_set(b, j)) by {
        assert(!((a & (1usize << j) == (1usize << j)) && (b & (1usize << j) == (1usize << j)))) by (bit_vector)
            requires j < 64, a & b == 0;
    }
}

// Toggle all bits selected by the supplied mask.
fn toggle_mask(a: usize, mask: usize) -> (out: usize)
    ensures forall|j: usize| j < 64 ==> (#[trigger] is_bit_set(out, j) <==> (is_bit_set(a, j) != is_bit_set(mask, j)))
{
    proof { lemma_is_bit_set(); }
    a ^ mask
}

}
