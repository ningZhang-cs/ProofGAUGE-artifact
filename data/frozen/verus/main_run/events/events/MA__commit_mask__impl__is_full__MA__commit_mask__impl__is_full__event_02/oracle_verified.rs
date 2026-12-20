#![verifier::exec_allows_no_decreases_clause]
use vstd::prelude::*;


fn main() {}

verus! {
    global size_of u64==8;

pub const INTPTR_SHIFT: u64 = 3;

pub const INTPTR_SIZE: u64 = 8;

pub const SLICE_SHIFT: u64 = 13 + INTPTR_SHIFT;

pub const SLICE_SIZE: u64 = 65536; //(1 << SLICE_SHIFT);

pub const SEGMENT_SHIFT: u64 = 9 + SLICE_SHIFT;


pub const SEGMENT_SIZE: u64 = (1 << SEGMENT_SHIFT);

pub const SLICES_PER_SEGMENT: u64 = (SEGMENT_SIZE / SLICE_SIZE);

pub const COMMIT_MASK_BITS: u64 = SLICES_PER_SEGMENT;


#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}

	#[verifier::external_body]
proof fn lemma_obtain_bit_index_2(a: usize) -> (b: usize)
    requires a != !0usize
    ensures
        b < 64,
        !is_bit_set(a, b)
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn lemma_is_bit_set()
    ensures
        forall|j: usize| j < 64 ==> !(#[trigger] is_bit_set(0, j)),
        forall|j: usize| is_bit_set(!0usize, j),
        forall|a: usize, b: usize, j: usize| #[trigger] is_bit_set(a | b, j)  <==> is_bit_set(a, j) || is_bit_set(b, j),
        forall|a: usize, b: usize, j: usize| j < 64 ==> (#[trigger] is_bit_set(a & !b, j) <==> is_bit_set(a, j) && !is_bit_set(b, j)),
        forall|a: usize, b: usize, j: usize| #[trigger] is_bit_set(a & b, j)  <==> is_bit_set(a, j) && is_bit_set(b, j),
        // Implied by previous properties, possibly too aggressive trigger
        forall|a: usize, b: usize, j: usize| j < 64 ==> (a & b == 0) ==> !(#[trigger] is_bit_set(a, j) && #[trigger] is_bit_set(b, j)),
	{
		unimplemented!()
	}

pub struct CommitMask {
    mask: [usize; 8],     // size = COMMIT_MASK_FIELD_COUNT
}

impl CommitMask{

    pub closed spec fn view(&self) -> Set<int> {
        Set::new(|t: (int, usize)|
                 0 <= t.0 < 8 && t.1 < 64
                 && is_bit_set(self.mask[t.0], t.1)
        ).map(|t: (int, usize)| t.0 * 64 + t.1)
    }

	#[verifier::external_body]
    proof fn lemma_view(&self)
        ensures
        // forall|i: int| self@.contains(i) ==> i < 512,
        // TODO: this isn't currently used but probably will need it (-> check later)
        (forall|i: int| self@.contains(i) ==> {
            let a = i / usize::BITS as int;
            let b = (i % usize::BITS as int) as usize;
            &&& a * 64 + b == i
            &&& is_bit_set(self.mask[a], b)
        }),
        forall|a: int, b: usize| 0 <= a < 8 && b < 64 && is_bit_set(self.mask[a], b)
            ==> #[trigger] self@.contains(a * 64 + b),
	{
		unimplemented!()
	}

    pub fn is_full(&self) -> (b: bool)
    ensures b == (self@ == Set::new(|i: int| 0 <= i < COMMIT_MASK_BITS))
    {
        proof { lemma_is_bit_set(); self.lemma_view(); assert(COMMIT_MASK_BITS == 512) by (compute); }
        let mut i = 8;
        while i > 0
            invariant
                0 <= i <= 8,
                COMMIT_MASK_BITS == 512,
                forall|j: int| i <= j < 8 ==> self.mask[j] == !0usize,
        {
            i = i - 1;
            if self.mask[i] != (!0usize) {
                proof {
                    let bit = lemma_obtain_bit_index_2(self.mask[i as int]);
                    let pos = i as int * 64 + bit;
                    assert(!self@.contains(pos)) by {
                        if self@.contains(pos) {
                            assert(pos / 64 == i);
                            assert(pos % 64 == bit);
                        }
                    }
                    assert(Set::new(|j: int| 0 <= j < COMMIT_MASK_BITS).contains(pos));
                }
                return false;
            }
        }
        proof {
            assert(self@ == Set::new(|j: int| 0 <= j < COMMIT_MASK_BITS)) by {
                assert forall|j: int| self@.contains(j) <==> 0 <= j < COMMIT_MASK_BITS by {
                    if self@.contains(j) {
                        reveal(CommitMask::view);
                        let t = choose|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1) && t.0 * 64 + t.1 == j;
                        assert(0 <= j < 512);
                    } else if 0 <= j < COMMIT_MASK_BITS {
                        let a = j / 64;
                        let b = (j % 64) as usize;
                        assert(0 <= a < 8 && b < 64);
                        assert(self.mask[a] == !0usize);
                        assert(is_bit_set(self.mask[a], b));
                        assert(self@.contains(a * 64 + b));
                        assert(a * 64 + b == j);
                    }
                }
            }
        }
        true
    }
}
}
