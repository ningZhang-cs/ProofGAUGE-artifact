#![verifier::exec_allows_no_decreases_clause]
use vstd::prelude::*;


fn main() {}

verus! {
    global size_of usize==8;

pub const INTPTR_SHIFT: u64 = 3;

pub const INTPTR_SIZE: u64 = 8;

pub const SLICE_SHIFT: u64 = 13 + INTPTR_SHIFT;

pub const SLICE_SIZE: u64 = 65536; //(1 << SLICE_SHIFT);

pub const SEGMENT_SHIFT: u64 = 9 + SLICE_SHIFT;

pub const SEGMENT_SIZE: u64 = (1 << SEGMENT_SHIFT);

pub const SLICES_PER_SEGMENT: u64 = (SEGMENT_SIZE / SLICE_SIZE);

pub const COMMIT_MASK_BITS: u64 = SLICES_PER_SEGMENT;
pub const COMMIT_MASK_FIELD_COUNT: u64 = COMMIT_MASK_BITS / (usize::BITS as u64);


spec fn mod64(x: usize) -> usize { x % 64 }

spec fn div64(x: usize) -> usize { x / 64 }

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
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

    fn bit(&self, p: usize) -> (b: bool)
        requires p < 512,
        ensures b == self@.contains(p as int),
    {
        let a = p / 64;
        let b = p % 64;
        let x = self.mask[a];
        let v = (x & (1usize << b)) != 0;
        proof {
            self.lemma_view();
            reveal(is_bit_set);
            assert((1usize << b) != 0) by (bit_vector) requires b < 64;
            assert(((x & (1usize << b)) != 0) == ((x & (1usize << b)) == (1usize << b))) by (bit_vector) requires b < 64;
            if self@.contains(p as int) {
                assert(p as int / 64 == a as int);
                assert((p as int % 64) as usize == b);
            }
            assert(a * 64 + b == p);
        }
        v
    }
    pub fn next_run(&self, idx: usize) -> (res: (usize, usize))
        requires idx < COMMIT_MASK_BITS,
        ensures ({ let (next_idx, count) = res;
            next_idx + count <= COMMIT_MASK_BITS
            && idx <= next_idx
            && (forall |t: int| idx <= t < next_idx ==> !self@.contains(t))
            && (forall |t| next_idx <= t < next_idx + count ==> self@.contains(t))
        }),
    {
        assert(COMMIT_MASK_BITS == 512) by (compute);
        let mut p = idx;
        while p < 512 && !self.bit(p)
            invariant idx <= p <= 512,
                forall |t: int| idx <= t < p ==> !self@.contains(t),
        { p += 1; }
        let start = p;
        while p < 512 && self.bit(p)
            invariant idx <= start <= p <= 512,
                forall |t: int| idx <= t < start ==> !self@.contains(t),
                forall |t: int| start <= t < p ==> self@.contains(t),
        { p += 1; }
        (start, p - start)
    }
}
}
