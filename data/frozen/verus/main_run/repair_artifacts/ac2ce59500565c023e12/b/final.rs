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

        proof {
            assert(COMMIT_MASK_BITS == 512) by (compute);
            assert(COMMIT_MASK_FIELD_COUNT == 8) by (compute);
            self.lemma_view();
        }

        let mut i: usize = idx / usize::BITS as usize;
        let mut ofs: usize = idx % usize::BITS as usize;
        let mut mask: usize = 0;

        // Changed loop condition to use 8 rather than COMMIT_MASK_FIELD_COUNT due to
        // https://github.com/verus-lang/verus/issues/925
        while i < 8
            invariant
                i <= 8,
                ofs < 64,
                idx <= i * 64 + ofs,
                forall |t: int| idx <= t < i * 64 + ofs ==> !self@.contains(t),
                mask == 0 || (i < 8 && mask == self.mask[i as int] >> ofs && mask & 1 == 1),
            ensures
                i <= 8,
                ofs < 64,
                idx <= i * 64 + ofs,
                forall |t: int| idx <= t < i * 64 + ofs ==> !self@.contains(t),
                i < 8 ==> mask == self.mask[i as int] >> ofs && mask & 1 == 1,
        {
            mask = self.mask[i] >> ofs;
            if mask != 0 {
                while mask & 1 == 0
                    invariant
                        i < 8,
                        ofs < 64,
                        mask != 0,
                        mask == self.mask[i as int] >> ofs,
                        idx <= i * 64 + ofs,
                        forall |t: int| idx <= t < i * 64 + ofs ==> !self@.contains(t),
                {
                    proof {
                        let word = self.mask[i as int];
                        assert(!is_bit_set(word, ofs)) by {
                            reveal(is_bit_set);
                            assert(word & (1usize << ofs) != (1usize << ofs)) by (bit_vector)
                                requires ofs < 64, (word >> ofs) & 1 == 0;
                        }
                        assert(!self@.contains((i * 64 + ofs) as int)) by {
                            if self@.contains((i * 64 + ofs) as int) {
                                self.lemma_view();
                                assert((i * 64 + ofs) / 64 == i);
                                assert((i * 64 + ofs) % 64 == ofs);
                            }
                        }
                        assert(ofs < 63) by (bit_vector)
                            requires ofs < 64, mask != 0, mask & 1 == 0,
                                mask == word >> ofs;
                        assert((word >> ofs) >> 1usize
                            == word >> (ofs + 1)) by (bit_vector)
                            requires ofs < 63;
                        assert(mask >> 1usize != 0) by (bit_vector)
                            requires mask != 0, mask & 1 == 0;
                    }
                    mask = mask >> 1usize;
                    ofs += 1;
                }
                proof {
                    assert(mask & 1 == 1) by (bit_vector) requires mask & 1 != 0;
                }
                break;
            }
            proof {
                assert forall |t: int| idx <= t < (i + 1) * 64 implies !self@.contains(t) by {
                    if t >= i * 64 + ofs {
                        let k = (t - i * 64) as usize;
                        assert(ofs <= k < 64);
                        let word = self.mask[i as int];
                        assert(!is_bit_set(word, k)) by {
                            reveal(is_bit_set);
                            assert(word & (1usize << k) != (1usize << k)) by (bit_vector)
                                requires ofs <= k < 64, word >> ofs == 0;
                        }
                        if self@.contains(t) {
                            self.lemma_view();
                            assert(t / 64 == i);
                            assert(t % 64 == k);
                        }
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
            loop
                invariant_except_break
                    next_idx < 512,
                    COMMIT_MASK_FIELD_COUNT == 8,
                    i < 8,
                    next_idx + count < (i + 1) * 64,
                    i * 64 <= next_idx + count,
                    mask == self.mask[i as int] >> ((next_idx + count - i * 64) as usize),
                    mask & 1 == 1,
                    forall |t: int| next_idx <= t < next_idx + count ==> self@.contains(t),
                ensures
                    next_idx + count <= 512,
                    forall |t: int| next_idx <= t < next_idx + count ==> self@.contains(t),
            {
                loop
                    invariant_except_break
                        next_idx < 512,
                        i < 8,
                        i * 64 <= next_idx + count < (i + 1) * 64,
                        mask == self.mask[i as int] >> ((next_idx + count - i * 64) as usize),
                        mask & 1 == 1,
                        forall |t: int| next_idx <= t < next_idx + count ==> self@.contains(t),
                    ensures
                        i < 8,
                        next_idx < 512,
                        i * 64 < next_idx + count <= (i + 1) * 64,
                        next_idx + count < (i + 1) * 64 ==> mask == self.mask[i as int] >> ((next_idx + count - i * 64) as usize),
                        next_idx + count == (i + 1) * 64 ==> mask == 0,
                        forall |t: int| next_idx <= t < next_idx + count ==> self@.contains(t),
                {
                    proof {
                        let k = (next_idx + count - i * 64) as usize;
                        let word = self.mask[i as int];
                        assert(k < 64);
                        assert(word & (1usize << k) == 1usize << k) by (bit_vector)
                            requires k < 64, (word >> k) & 1 == 1;
                        reveal(is_bit_set);
                        assert(is_bit_set(word, k));
                        self.lemma_view();
                        assert(self@.contains(i * 64 + k));
                        if k < 63 {
                            assert((word >> k) >> 1usize == word >> (k + 1)) by (bit_vector)
                                requires k < 63;
                        } else {
                            assert((word >> k) >> 1usize == 0) by (bit_vector)
                                requires k == 63;
                        }
                    }
                    count += 1;
                    mask = mask >> 1usize;

                    if (mask & 1) != 1 {
                        break;
                    }
                    proof {
                        assert(mask != 0) by (bit_vector) requires mask & 1 == 1;
                        assert(next_idx + count < (i + 1) * 64);
                    }
                }

                proof {
                    assert((i + 1) * 64 % 64 == 0);
                    assert(next_idx + count == (i + 1) * 64 ==> (next_idx + count) % 64 == 0);
                    assert((next_idx + count) % 64 == 0 ==> next_idx + count == (i + 1) * 64);
                }
                if ((next_idx + count) % usize::BITS as usize) == 0 {
                    i += 1;
                    if i >= COMMIT_MASK_FIELD_COUNT as usize {
                        break;
                    }
                    mask = self.mask[i];
                    ofs = 0;
                    proof {
                        assert(next_idx + count == i * 64);
                        let word = self.mask[i as int];
                        assert(mask == word >> 0usize) by (bit_vector)
                            requires mask == word;
                    }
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
