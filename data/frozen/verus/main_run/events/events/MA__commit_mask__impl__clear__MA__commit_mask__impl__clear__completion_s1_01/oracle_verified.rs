#![verifier::exec_allows_no_decreases_clause]
use vstd::prelude::*;


fn main() {}


verus! {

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

    pub fn clear(&mut self, other: &CommitMask) -> (removed: bool)
        ensures
            self@ == old(self)@.difference(other@),
            removed <==> old(self)@.contains(0) && other@.contains(0)
    {
        let mut removed = false;
        let mut i = 0;
        while i < 8
            invariant
                0 <= i <= 8,
                forall|j: int| 0 <= j < i ==> self.mask[j] == (old(self).mask[j] & !other.mask[j]),
                forall|j: int| i <= j < 8 ==> self.mask[j] == old(self).mask[j],
                removed == (i > 0 && (old(self).mask[0] & other.mask[0] & 1) != 0),
        {
            let m = self.mask[i];
            removed = removed || (i == 0 && (m & other.mask[i] & 1) != 0);
            self.mask.set(i, m & !other.mask[i]);
            i += 1;
        }
        proof {
            lemma_is_bit_set();
            self.lemma_view();
            old(self).lemma_view();
            other.lemma_view();
            assert forall|x: int| self@.contains(x) <==> old(self)@.difference(other@).contains(x) by {
                if self@.contains(x) {
                    let a = x / 64;
                    let b = (x % 64) as usize;
                    assert(0 <= a < 8 && b < 64) by {
                        reveal(CommitMask::view);
                    }
                }
                if old(self)@.contains(x) {
                    let a = x / 64;
                    let b = (x % 64) as usize;
                    assert(0 <= a < 8 && b < 64) by {
                        reveal(CommitMask::view);
                    }
                }
                if other@.contains(x) {
                    let a = x / 64;
                    let b = (x % 64) as usize;
                    assert(0 <= a < 8 && b < 64) by {
                        reveal(CommitMask::view);
                    }
                }
            }
            assert((1usize << 0) == 1usize) by (bit_vector);
            let x = old(self).mask[0];
            let y = other.mask[0];
            assert(is_bit_set(old(self).mask[0], 0) <==> (old(self).mask[0] & 1) != 0) by {
                reveal(is_bit_set);
                assert((x & 1 == 1) <==> (x & 1 != 0)) by (bit_vector);
            }
            assert(is_bit_set(other.mask[0], 0) <==> (other.mask[0] & 1) != 0) by {
                reveal(is_bit_set);
                assert((y & 1 == 1) <==> (y & 1 != 0)) by (bit_vector);
            }
            assert((x & y & 1 != 0) <==> ((x & 1 != 0) && (y & 1 != 0))) by (bit_vector);
            if old(self)@.contains(0) {
                assert(is_bit_set(old(self).mask[0int / usize::BITS as int], (0int % usize::BITS as int) as usize));
            }
            if is_bit_set(old(self).mask[0], 0) { assert(old(self)@.contains(0 * 64 + 0usize)); }
            assert(old(self)@.contains(0) <==> is_bit_set(old(self).mask[0], 0));
            if other@.contains(0) {
                assert(is_bit_set(other.mask[0int / usize::BITS as int], (0int % usize::BITS as int) as usize));
            }
            if is_bit_set(other.mask[0], 0) { assert(other@.contains(0 * 64 + 0usize)); }
            assert(other@.contains(0) <==> is_bit_set(other.mask[0], 0));
            assert(self@ == old(self)@.difference(other@));
        }
        removed
    }
}

}
