#![verifier::exec_allows_no_decreases_clause]
use vstd::prelude::*;


fn main(){}

verus! {

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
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

    pub closed spec fn word_at(&self, i: int) -> usize {
        self.mask[i]
    }

    pub fn any_set(&self, other: &CommitMask) -> (res: bool)
        ensures
            res == !self@.disjoint(other@),
            res == (exists|i: int| 0 <= i < 8 && self.word_at(i) & other.word_at(i) != 0),
    {
        proof {
            reveal(CommitMask::word_at);
            lemma_is_bit_set();
            self.lemma_view();
            other.lemma_view();
        }
        let mut i: usize = 0;
        while i < 8
            invariant
                0 <= i <= 8,
                forall|j: int| 0 <= j < i ==> self.mask[j] & other.mask[j] == 0,
        {
            if self.mask[i] & other.mask[i] != 0 {
                proof {
                    lemma_is_bit_set();
                    self.lemma_view();
                    other.lemma_view();
                    reveal(CommitMask::word_at);
                    let b = lemma_obtain_bit_index_1(self.mask[i as int] & other.mask[i as int]);
                    assert(is_bit_set(self.mask[i as int], b));
                    assert(is_bit_set(other.mask[i as int], b));
                    assert(self@.contains(i as int * 64 + b));
                    assert(other@.contains(i as int * 64 + b));
                    assert(!self@.disjoint(other@));
                    assert(exists|j: int| 0 <= j < 8 && self.word_at(j) & other.word_at(j) != 0) by {
                        assert(self.word_at(i as int) & other.word_at(i as int) != 0);
                    }
                }
                return true;
            }
            i += 1;
        }
        proof {
            lemma_is_bit_set();
            self.lemma_view();
            other.lemma_view();
            reveal(CommitMask::word_at);
            assert(self@.disjoint(other@)) by {
                assert forall|x: int| self@.contains(x) implies !other@.contains(x) by {
                    if other@.contains(x) {
                        reveal(CommitMask::view);
                        assert(0 <= x < 512);
                        let a = x / 64;
                        let b = (x % 64) as usize;
                        assert(0 <= a < 8);
                        assert(b < 64);
                        assert(is_bit_set(self.mask[a], b));
                        assert(is_bit_set(other.mask[a], b));
                        assert(self.mask[a] & other.mask[a] == 0);
                    }
                }
            }
        }
        return false;
    }
}

}
