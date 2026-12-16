#![verifier::exec_allows_no_decreases_clause]
use vstd::prelude::*;


fn main(){}


verus! {

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}

#[verifier::external_body]
proof fn lemma_obtain_bit_index_3(a: usize, b: usize) -> (i: usize)
    requires a & b != b
    ensures
        i < 64,
        !is_bit_set(a, i),
        is_bit_set(b, i),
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

    pub fn all_set(&self, other: &CommitMask, words: usize) -> (res: bool)
        requires words <= 8,
        ensures res == (forall|x: int| 0 <= x < words * 64 && other@.contains(x) ==> self@.contains(x))
    {
        proof { self.lemma_view(); other.lemma_view(); lemma_is_bit_set(); }
        let mut i = 0;
        while i < words
            invariant i <= words, words <= 8,
                forall|k: int| 0 <= k < i ==> self.mask[k] & other.mask[k] == other.mask[k],
        {
            if self.mask[i] & other.mask[i] != other.mask[i] {
                proof {
                    let b = lemma_obtain_bit_index_3(self.mask[i as int], other.mask[i as int]);
                    self.lemma_view(); other.lemma_view();
                    assert(0 <= (i as int) < 8);
                    assert(is_bit_set(other.mask[i as int], b));
                    assert(forall|a: int, c: usize| 0 <= a < 8 && c < 64 && is_bit_set(other.mask[a], c) ==> #[trigger] other@.contains(a * 64 + c));
                    assert(other@.contains(i as int * 64 + b));
                    if self@.contains(i as int * 64 + b) {
                        assert((i as int * 64 + b) / 64 == i as int) by (nonlinear_arith)
                            requires i < 8, b < 64;
                        assert((i as int * 64 + b) % 64 == b) by (nonlinear_arith)
                            requires i < 8, b < 64;
                    }
                    assert(!self@.contains(i as int * 64 + b));
                    assert(i as int * 64 + b < words * 64) by (nonlinear_arith)
                        requires i < words, b < 64;
                }
                return false;
            }
            i = i + 1;
        }
        proof {
            self.lemma_view(); other.lemma_view(); lemma_is_bit_set();
            assert(forall|x: int| 0 <= x < words * 64 && other@.contains(x) ==> self@.contains(x)) by {
                assert forall|x: int| 0 <= x < words * 64 && other@.contains(x) implies self@.contains(x) by {
                    reveal(CommitMask::view);
                    assert(exists|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(other.mask[t.0], t.1) && t.0 * 64 + t.1 == x);
                    let t = choose|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(other.mask[t.0], t.1) && t.0 * 64 + t.1 == x;
                    assert(t.0 < words) by (nonlinear_arith)
                        requires 0 <= t.0 < 8, t.1 < 64, t.0 * 64 + t.1 == x, 0 <= x < words * 64;
                    assert(is_bit_set(self.mask[t.0] & other.mask[t.0], t.1));
                    assert(is_bit_set(self.mask[t.0], t.1));
                }
            }
        }
        return true;
    }
}

}
