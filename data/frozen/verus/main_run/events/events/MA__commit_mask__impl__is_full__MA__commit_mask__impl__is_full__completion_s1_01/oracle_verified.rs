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

    pub closed spec fn word_full(&self, k: int) -> bool {
        0 <= k < 8 && self.mask[k] == !0usize
    }

    pub fn is_full(&self) -> (result: (bool, Option<usize>))
    ensures
        result.0 == (self@ == Set::new(|i: int| 0 <= i < COMMIT_MASK_BITS)),
        result.0 <==> result.1 is None,
        result.1 is Some ==> {
            let k = result.1->Some_0;
            &&& k < 8
            &&& !self.word_full(k as int)
            &&& forall|j: int| 0 <= j < k ==> self.word_full(j)
        },
    {

        proof { assert(COMMIT_MASK_BITS == 512) by (compute); }
        let mut i = 0;
        while i < 8
            invariant
                COMMIT_MASK_BITS == 512,
                0 <= i <= 8,
                forall|j: int| 0 <= j < i ==> self.mask[j] == !0usize,
        {
            if self.mask[i] != (!0usize) {
                proof {
                    self.lemma_view();
                    let bit = lemma_obtain_bit_index_2(self.mask[i as int]);
                    let index = (i as int) * 64 + bit as int;
                    assert(0 <= index < COMMIT_MASK_BITS);
                    assert(!self@.contains(index)) by {
                        if self@.contains(index) {
                            assert(index / 64 == i);
                            assert(index % 64 == bit);
                        }
                    }
                    assert(self@ != Set::new(|i: int| 0 <= i < COMMIT_MASK_BITS));
                }
                return (false, Some(i));
            }
            i = i + 1;
        }

        proof {
            self.lemma_view();
            lemma_is_bit_set();
            assert(self@ == Set::new(|i: int| 0 <= i < COMMIT_MASK_BITS)) by {
                assert forall|x: int| self@.contains(x) <==> 0 <= x < COMMIT_MASK_BITS by {
                    if self@.contains(x) {
                        reveal(CommitMask::view);
                        assert(exists|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64
                            && is_bit_set(self.mask[t.0], t.1) && t.0 * 64 + t.1 == x);
                        let t = choose|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64
                            && is_bit_set(self.mask[t.0], t.1) && t.0 * 64 + t.1 == x;
                        assert(0 <= x < COMMIT_MASK_BITS);
                    } else if 0 <= x < COMMIT_MASK_BITS {
                        let a = x / 64;
                        let b = (x % 64) as usize;
                        assert(0 <= a < 8 && b < 64);
                        assert(a * 64 + b == x);
                        assert(is_bit_set(self.mask[a], b));
                        assert(self@.contains(x));
                    }
                }
            }
        }
        return (true, None);
    }
}

}
