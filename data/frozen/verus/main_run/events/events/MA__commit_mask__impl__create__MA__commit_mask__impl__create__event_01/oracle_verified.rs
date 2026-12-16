#![verifier::exec_allows_no_decreases_clause]
use vstd::prelude::*;


fn main(){}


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

spec fn mod64(x: usize) -> usize { x % 64 }

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}

	#[verifier::external_body]
proof fn lemma_bitmask_to_is_bit_set(n: usize, o: usize)
    requires
        n < 64,
        o <= 64 - n,
    ensures ({
        let m = sub(1usize << n, 1) << o;
        &&& forall|j: usize| j < o           ==> !is_bit_set(m, j)
        &&& forall|j: usize| o <= j < o + n  ==> is_bit_set(m, j)
        &&& forall|j: usize| o + n <= j < 64 ==> !is_bit_set(m, j)
}),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn lemma_obtain_bit_index_1(a: usize) -> (b: usize)
    requires a != 0
    ensures
        b < 64,
        is_bit_set(a, b)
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
    pub mask: [usize; 8],     // size = COMMIT_MASK_FIELD_COUNT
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

	#[verifier::external_body]
    proof fn lemma_change_one_entry(&self, other: &Self, i: int)
        requires
            0 <= i < 8,
            self.mask[i] == 0,
            forall|j: int| 0 <= j < i ==> other.mask[j] == self.mask[j],
            forall|j: int| i < j < 8 ==> other.mask[j] == self.mask[j],
        ensures
            other@ == self@.union(Set::new(|b: usize| b < 64 && is_bit_set(other.mask[i], b)).map(|b: usize| 64 * i + b)),
	{
		unimplemented!()
	}

    #[verifier::external_body]
    pub fn create_full(&mut self)
        ensures self@ == Set::new(|i: int| 0 <= i < COMMIT_MASK_BITS),
	{
		unimplemented!()
	}

    pub fn create(&mut self, idx: usize, count: usize)
        requires
            idx + count <= COMMIT_MASK_BITS,
            old(self)@ == Set::<int>::empty(),
        ensures
            self@ == Set::new(|i: int| idx <= i < idx + count),
            forall|j: int| 0 <= j < 8 && (j * 64 + 64 <= idx || idx + count <= j * 64)
                ==> self.mask[j] == 0,
    {
        assert(COMMIT_MASK_BITS == 512) by (compute);
        proof {
            self.lemma_view();
            assert forall|j: int| 0 <= j < 8 implies self.mask[j] == 0 by {
                if self.mask[j] != 0 {
                    let b = lemma_obtain_bit_index_1(self.mask[j]);
                    assert(self@.contains(j * 64 + b));
                    assert(!self@.contains(j * 64 + b));
                }
            }
        }
        if count == COMMIT_MASK_BITS as usize {
            self.create_full();
        } else if count == 0 {
        } else {
            let mut i = idx / usize::BITS as usize;
            let mut ofs: usize = idx % usize::BITS as usize;
            let mut bitcount = count;

            while bitcount > 0
                invariant
                    idx + count <= 512,
                    0 < count < 512,
                    i <= 8,
                    ofs < 64,
                    bitcount <= count,
                    bitcount > 0 ==> i * 64 + ofs == idx + count - bitcount,
                    forall|j: int| i <= j < 8 ==> self.mask[j] == 0,
                    self@ == Set::new(|k: int| idx <= k < idx + count - bitcount),
                decreases bitcount
            {
                proof { assert(i < 8); }
                let avail = usize::BITS as usize - ofs;
                let c = if bitcount > avail { avail } else { bitcount };
                proof { assert(c > 0 && c <= 64 && ofs + c <= 64); }
                let mask = if c >= usize::BITS as usize {
                    !0usize
                } else {
                    proof {
                        assert((1usize << c) >= 1) by (bit_vector) requires c < 64;
                    }
                    ((1usize << c) - 1) << ofs
                };
                proof {
                    if c == 64 { lemma_is_bit_set(); }
                    else { lemma_bitmask_to_is_bit_set(c, ofs); }
                }
                let ghost before = *self;
                self.mask.set(i, mask);
                proof {
                    before.lemma_change_one_entry(self, i as int);
                    assert(self@ == Set::new(|k: int| idx <= k < idx + count - (bitcount - c))) by {
                        assert forall|k: int| self@.contains(k) <==> idx <= k < idx + count - (bitcount - c) by {
                            if self@.contains(k) && !(idx <= k < idx + count - (bitcount - c)) {
                                assert(exists|b: usize| b < 64 && is_bit_set(mask, b) && k == 64 * i + b);
                                let b = choose|b: usize| b < 64 && is_bit_set(mask, b) && k == 64 * i + b;
                            }
                            if idx <= k < idx + count - (bitcount - c) && !self@.contains(k) {
                                let b = (k - 64 * i) as usize;
                                assert(b < 64);
                                assert(is_bit_set(mask, b));
                                assert(Set::new(|b: usize| b < 64 && is_bit_set(mask, b)).contains(b));
                                assert(Set::new(|b: usize| b < 64 && is_bit_set(mask, b)).map(|b: usize| 64 * i as int + b).contains(k));
                                assert(self@.contains(k));
                            }
                        }
                    }
                }
                bitcount -= c;
                ofs = 0;
                i += 1;
            }
        }
        proof {
            self.lemma_view();
            assert forall|j: int| 0 <= j < 8 && (j * 64 + 64 <= idx || idx + count <= j * 64)
                implies self.mask[j] == 0 by {
                if self.mask[j] != 0 {
                    let b = lemma_obtain_bit_index_1(self.mask[j]);
                    assert(self@.contains(j * 64 + b));
                    assert(!self@.contains(j * 64 + b));
                }
            }
        }
    }
}

}
