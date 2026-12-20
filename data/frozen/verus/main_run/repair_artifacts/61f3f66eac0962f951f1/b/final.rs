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

    pub fn set(&mut self, other: &CommitMask, words: usize)
        requires words <= 8
        ensures self@ == old(self)@.union(other@.intersect(Set::new(|x: int| 0 <= x < words * 64)))
    {
        let mut i = 0;
        while i < words
            invariant
                0 <= i <= words <= 8,
                forall|j: int| 0 <= j < i ==> self.mask[j] == (old(self).mask[j] | other.mask[j]),
                forall|j: int| i <= j < 8 ==> self.mask[j] == old(self).mask[j],
        {
            let m = self.mask[i];
            self.mask.set(i, m | other.mask[i]);
            i += 1;
        }
        proof {
            lemma_is_bit_set();
            let s = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1));
            let a = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(old(self).mask[t.0], t.1));
            let b = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && t.0 < words && is_bit_set(other.mask[t.0], t.1));
            let all_b = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(other.mask[t.0], t.1));
            assert(s =~= a.union(b));
            reveal(CommitMask::view);
            assert forall|x: int| self@.contains(x) implies old(self)@.union(other@.intersect(Set::new(|x: int| 0 <= x < words * 64))).contains(x) by {
                let t = choose|t: (int, usize)| s.contains(t) && x == t.0 * 64 + t.1;
                assert(a.contains(t) || b.contains(t));
                if a.contains(t) { assert(old(self)@.contains(x)); }
                else {
                    assert(all_b.contains(t));
                    assert(other@.contains(x));
                    assert(0 <= x < words * 64);
                }
            }
            assert forall|x: int| old(self)@.union(other@.intersect(Set::new(|x: int| 0 <= x < words * 64))).contains(x) implies self@.contains(x) by {
                if old(self)@.contains(x) {
                    let t = choose|t: (int, usize)| a.contains(t) && x == t.0 * 64 + t.1;
                    assert(s.contains(t));
                } else {
                    let t = choose|t: (int, usize)| all_b.contains(t) && x == t.0 * 64 + t.1;
                    assert(b.contains(t));
                    assert(s.contains(t));
                }
            }
            assert(self@ =~= old(self)@.union(other@.intersect(Set::new(|x: int| 0 <= x < words * 64))));
        }
    }
}

}
