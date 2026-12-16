use vstd::prelude::*;

fn main() {}

verus!{

global size_of usize == 8;

macro_rules! bit {
    ($v:expr) => {
        1usize << $v
    }
}

pub(crate) use bit;

// File: spec_t/mmu/translation.rs
pub const MASK_DIRTY_ACCESS: usize = bit!(5) | bit!(6);

pub const MASK_NEG_DIRTY_ACCESS: usize = !MASK_DIRTY_ACCESS;


// Reset both hardware flags, then mark the entry accessed.
pub fn mark_accessed(v: usize) -> (result: usize)
    ensures
        result == (v & MASK_NEG_DIRTY_ACCESS) | bit!(5),
        result & MASK_DIRTY_ACCESS == bit!(5),
{
    proof { lemma_bitvector_facts(); }
    (v & MASK_NEG_DIRTY_ACCESS) | bit!(5)
}

// File: impl_u/l2_impl.rs
pub proof fn lemma_bitvector_facts()
    ensures
        forall|v: usize| v & bit!(5) == 0 && v & bit!(6) == 0 ==> #[trigger] (v & MASK_NEG_DIRTY_ACCESS) == v,
        forall|v: usize, i: usize| i < 64 ==> v & bit!(i) != bit!(i) <==> v & bit!(i) == 0,
        forall|v: usize| 0 & v == 0,
        forall|v: usize, m: usize| v & m & m == v & m,
        forall|v: usize| v & bit!(0) == #[trigger] (v & MASK_NEG_DIRTY_ACCESS & bit!(0)),
        forall|v: usize| v == v | 0,
        forall|v: usize| #[trigger] ((v & MASK_NEG_DIRTY_ACCESS) | bit!(5)) & MASK_DIRTY_ACCESS == bit!(5),
{
    assert forall|v: usize| v & bit!(5) == 0 && v & bit!(6) == 0 implies (v & MASK_NEG_DIRTY_ACCESS) == v by {
        assert(MASK_NEG_DIRTY_ACCESS == !( (1usize << 5) | (1usize << 6))) by (bit_vector);
        assert(v & MASK_NEG_DIRTY_ACCESS == v) by (bit_vector)
            requires v & (1usize << 5) == 0, v & (1usize << 6) == 0,
                MASK_NEG_DIRTY_ACCESS == !((1usize << 5) | (1usize << 6));
    }
    assert forall|v: usize, i: usize| i < 64 ==> v & bit!(i) != bit!(i) <==> v & bit!(i) == 0 by {
        assert(i < 64 ==> v & bit!(i) != bit!(i) <==> v & bit!(i) == 0) by (bit_vector);
    }
    assert forall|v: usize| 0 & v == 0 by {
        assert(0usize & v == 0) by (bit_vector);
    }
    assert forall|v: usize, m: usize| v & m & m == v & m by {
        assert(v & m & m == v & m) by (bit_vector);
    }
    assert forall|v: usize| v & bit!(0) == (v & MASK_NEG_DIRTY_ACCESS & bit!(0)) by {
        assert(MASK_NEG_DIRTY_ACCESS == !((1usize << 5) | (1usize << 6))) by (bit_vector);
        assert(v & bit!(0) == (v & MASK_NEG_DIRTY_ACCESS & bit!(0))) by (bit_vector)
            requires MASK_NEG_DIRTY_ACCESS == !((1usize << 5) | (1usize << 6));
    }
    assert forall|v: usize| v == v | 0 by {
        assert(v == v | 0) by (bit_vector);
    }
    assert forall|v: usize| #[trigger] ((v & MASK_NEG_DIRTY_ACCESS) | bit!(5)) & MASK_DIRTY_ACCESS == bit!(5) by {
        assert(MASK_DIRTY_ACCESS == ((1usize << 5) | (1usize << 6))) by (bit_vector);
        assert(MASK_NEG_DIRTY_ACCESS == !((1usize << 5) | (1usize << 6))) by (bit_vector);
        assert(((v & MASK_NEG_DIRTY_ACCESS) | bit!(5)) & MASK_DIRTY_ACCESS == bit!(5)) by (bit_vector)
            requires MASK_DIRTY_ACCESS == ((1usize << 5) | (1usize << 6)),
                MASK_NEG_DIRTY_ACCESS == !((1usize << 5) | (1usize << 6));
    }
}


}
