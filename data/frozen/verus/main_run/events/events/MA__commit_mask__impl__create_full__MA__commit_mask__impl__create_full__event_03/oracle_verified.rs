#![verifier::exec_allows_no_decreases_clause]
use vstd::prelude::*;


fn main(){}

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

impl CommitMask {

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

    pub fn create_full(&mut self, word_count: usize)
        requires word_count <= 8,
        ensures self@ == Set::new(|i: int| 0 <= i < word_count * 64),
    {
        let mut i = 0;
        while i < 8
            invariant
                i <= 8,
                forall|j: int| 0 <= j < i ==> self.mask[j] == (if j < word_count { !0usize } else { 0usize }),
        {
            self.mask.set(i, if i < word_count { !0usize } else { 0usize });
            i += 1;
        }
        proof {
            assert(COMMIT_MASK_BITS == 512) by (compute);
            lemma_is_bit_set();
            self.lemma_view();
            reveal(CommitMask::view);
            assert forall|x: int| self@.contains(x) implies 0 <= x < word_count * 64 by {
                let s = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1));
                assert(s.map(|t: (int, usize)| t.0 * 64 + t.1).contains(x));
                let t = choose|t: (int, usize)| s.contains(t) && t.0 * 64 + t.1 == x;
                assert(s.contains(t));
                if t.0 >= word_count {
                    assert(self.mask[t.0] == 0usize);
                    assert(!is_bit_set(0, t.1));
                }
                assert(t.0 < word_count);
                assert(x < word_count * 64) by (nonlinear_arith)
                    requires t.0 < word_count, t.1 < 64, x == t.0 * 64 + t.1;
            }
            assert forall|x: int| 0 <= x < word_count * 64 implies self@.contains(x) by {
                let a = x / 64;
                let b = (x % 64) as usize;
                assert(0 <= a < word_count && b < 64);
                assert(a * 64 + b == x);
                assert(is_bit_set(self.mask[a], b));
            }
            assert(self@ =~= Set::new(|x: int| 0 <= x < word_count * 64));
        }
    }
}

}
