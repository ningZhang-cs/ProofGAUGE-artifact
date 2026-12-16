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

    pub fn next_run(&self, idx: usize) -> (res: (usize, usize))
        requires 0 <= idx < COMMIT_MASK_BITS,
        ensures ({ let (next_idx, count) = res;
            next_idx + count <= COMMIT_MASK_BITS
            && idx <= next_idx
            && (forall |t: int| idx <= t < next_idx ==> !self@.contains(t))
            && (forall |t| next_idx <= t < next_idx + count ==> self@.contains(t))
        }),
        // This should be true, but isn't strictly needed to prove safety:
        //forall |t| idx <= t < next_idx ==> !self@.contains(t),
        // Likewise we could have a condition that `count` is not smaller than necessary
    {
        // Starting at idx, scan to find the first bit.

        proof { assert(COMMIT_MASK_BITS == 512 && COMMIT_MASK_FIELD_COUNT == 8) by (compute); }
        proof { self.lemma_view(); }
        let mut i: usize = idx / usize::BITS as usize;
        let mut ofs: usize = idx % usize::BITS as usize;
        let mut mask: usize = 0;

        // Changed loop condition to use 8 rather than COMMIT_MASK_FIELD_COUNT due to
        // https://github.com/verus-lang/verus/issues/925
        while i < 8
            invariant i <= 8, ofs < 64,
                idx <= i * 64 + ofs <= 512,
                forall |t: int| idx <= t < i * 64 + ofs ==> !self@.contains(t),
            ensures i <= 8, ofs < 64,
                idx <= i * 64 + ofs <= 512,
                forall |t: int| idx <= t < i * 64 + ofs ==> !self@.contains(t),
                i < 8 ==> mask == self.mask[i as int] >> ofs && mask & 1 == 1
        {
            mask = self.mask[i] >> ofs;
            if mask != 0 {
                while mask & 1 == 0
                    invariant ofs < 64, mask != 0,
                        mask == self.mask[i as int] >> ofs, i < 8,
                        idx <= i * 64 + ofs,
                        forall |t: int| idx <= t < i * 64 + ofs ==> !self@.contains(t)
                {
                    proof {
                        self.lemma_view();
                        let word = self.mask[i as int];
                        assert(!self@.contains((i * 64 + ofs) as int)) by {
                            if self@.contains((i * 64 + ofs) as int) {
                                assert(((i * 64 + ofs) as int) / 64 == i as int);
                                assert(((i * 64 + ofs) as int) % 64 == ofs as int);
                                reveal(is_bit_set);
                                assert(word & (1usize << ofs) == 0) by (bit_vector)
                                    requires ofs < 64, mask == word >> ofs, mask & 1 == 0;
                                assert(1usize << ofs != 0) by (bit_vector) requires ofs < 64;
                            }
                        }
                        assert(ofs < 63) by (bit_vector)
                            requires ofs < 64, mask != 0, mask & 1 == 0,
                                mask == word >> ofs;
                        assert((mask >> 1usize) == (word >> (ofs + 1))) by (bit_vector)
                            requires ofs < 63, mask == word >> ofs;
                        assert(mask >> 1usize != 0) by (bit_vector)
                            requires mask != 0, mask & 1 == 0;
                    }
                    mask = mask >> 1usize;
                    ofs += 1;
                }
                proof { assert(mask & 1 == 1) by (bit_vector) requires mask & 1 != 0; }
                break;
            }
            proof {
                self.lemma_view();
                assert forall |t: int| idx <= t < (i + 1) * 64 implies !self@.contains(t) by {
                    if t >= i * 64 + ofs && self@.contains(t) {
                        let b = (t - i * 64) as usize;
                        assert(t / 64 == i as int && t % 64 == b as int);
                        let word = self.mask[i as int];
                        reveal(is_bit_set);
                        assert(word & (1usize << b) == 0) by (bit_vector)
                            requires b < 64, ofs <= b, ofs < 64, word >> ofs == 0;
                        assert(1usize << b != 0) by (bit_vector) requires b < 64;
                    }
                }
            }
            i += 1;
            ofs = 0;
        }

        if i >= COMMIT_MASK_FIELD_COUNT as usize {
            (COMMIT_MASK_BITS as usize, 0)
        } else {
            // Count 1 bits in this run
            let mut count: usize = 0;
            let next_idx = i * usize::BITS as usize + ofs;
            proof { self.lemma_view(); }
            loop
                invariant_except_break COMMIT_MASK_FIELD_COUNT == 8, i < 8, next_idx < 512, next_idx + count < 512,
                    i * 64 <= next_idx + count < i * 64 + 64,
                    mask == self.mask[i as int] >> ((next_idx + count - i * 64) as usize),
                    mask & 1 == 1,
                    forall |t: int| next_idx <= t < next_idx + count ==> self@.contains(t),
                ensures next_idx + count <= 512,
                    forall |t: int| next_idx <= t < next_idx + count ==> self@.contains(t),
            {
                loop
                    invariant_except_break COMMIT_MASK_FIELD_COUNT == 8, i < 8, next_idx < 512, next_idx + count < 512,
                        i * 64 <= next_idx + count < i * 64 + 64,
                        mask == self.mask[i as int] >> ((next_idx + count - i * 64) as usize),
                        mask & 1 == 1,
                        forall |t: int| next_idx <= t < next_idx + count ==> self@.contains(t),
                    ensures i < 8, next_idx + count <= 512,
                        i * 64 < next_idx + count <= i * 64 + 64,
                        forall |t: int| next_idx <= t < next_idx + count ==> self@.contains(t),
                        next_idx + count == i * 64 + 64 ==> mask == 0,
                        next_idx + count < i * 64 + 64 ==>
                            mask == self.mask[i as int] >> ((next_idx + count - i * 64) as usize),
                {
                    proof {
                        self.lemma_view();
                        let b = (next_idx + count - i * 64) as usize;
                        let word = self.mask[i as int];
                        assert(is_bit_set(word, b)) by {
                            reveal(is_bit_set);
                            assert((word & (1usize << b)) == (1usize << b)) by (bit_vector)
                                requires b < 64, mask == word >> b, mask & 1 == 1;
                        }
                        assert(self@.contains(i as int * 64 + b as int));
                        assert(i as int * 64 + b as int == (next_idx + count) as int);
                    }
                    proof {
                        let b = (next_idx + count - i * 64) as usize;
                        let word = self.mask[i as int];
                        if b < 63 {
                            assert((mask >> 1usize) == (word >> (b + 1))) by (bit_vector)
                                requires b < 63, mask == word >> b;
                        } else {
                            assert(mask >> 1usize == 0) by (bit_vector)
                                requires b == 63, mask == word >> b;
                        }
                    }
                    count += 1;
                    mask = mask >> 1usize;

                    proof {
                        if next_idx + count == i * 64 + 64 {
                            assert(mask == 0);
                            assert(mask & 1 != 1) by (bit_vector) requires mask == 0;
                        }
                    }
                    if (mask & 1) != 1 {
                        break;
                    }
                }

                proof {
                    assert((next_idx + count) % 64 == 0 <==> next_idx + count == i * 64 + 64);
                }
                if ((next_idx + count) % usize::BITS as usize) == 0 {
                    i += 1;
                    if i >= COMMIT_MASK_FIELD_COUNT as usize {
                        break;
                    }
                    proof { assert(next_idx + count == i * 64); }
                    mask = self.mask[i];
                    proof {
                        let word = self.mask[i as int];
                        assert(word >> 0usize == word) by (bit_vector);
                    }
                    ofs = 0;
                }

                if (mask & 1) != 1 {
                    break;
                }
            }

            (next_idx, count)
        }
    }
}

}
