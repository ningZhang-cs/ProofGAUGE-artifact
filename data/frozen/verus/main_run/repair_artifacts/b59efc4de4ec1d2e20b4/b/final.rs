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

    pub fn clear(&mut self, other: &CommitMask, count: usize)
        requires count <= 8
        ensures self@ == old(self)@.difference(
            Set::new(|k: int| other@.contains(k) && 0 <= k < count * 64))
    {
        let mut i = 0;
        while i < count
            invariant
                0 <= i <= count,
                count <= 8,
                forall|j: int| 0 <= j < i ==> self.mask[j] == (old(self).mask[j] & !other.mask[j]),
                forall|j: int| i <= j < 8 ==> self.mask[j] == old(self).mask[j],
        {
            let m = self.mask[i];
            self.mask.set(i, m & !other.mask[i]);
            i += 1;
        }
        proof {
            lemma_is_bit_set();
            self.lemma_view();
            old(self).lemma_view();
            other.lemma_view();
            assert forall|x: int| self@.contains(x) <==> old(self)@.difference(Set::new(|k: int| other@.contains(k) && 0 <= k < count * 64)).contains(x) by {
                if self@.contains(x) || old(self)@.contains(x) || other@.contains(x) {
                    let a = x / 64;
                    let b = (x % 64) as usize;
                    assert(0 <= a < 8);
                    assert(b < 64);
                    assert(x == a * 64 + b);
                    if a < count {
                        assert(is_bit_set(self.mask[a], b) <==> is_bit_set(old(self).mask[a], b) && !is_bit_set(other.mask[a], b));
                    } else {
                        assert(is_bit_set(self.mask[a], b) <==> is_bit_set(old(self).mask[a], b));
                    }
                }
            }
            assert(self@ =~= old(self)@.difference(Set::new(|k: int| other@.contains(k) && 0 <= k < count * 64)));
        }
    }
}

}
