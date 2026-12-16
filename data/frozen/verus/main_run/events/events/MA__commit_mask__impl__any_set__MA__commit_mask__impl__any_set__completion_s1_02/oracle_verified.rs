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
    mask: [[usize; 4]; 2], // two groups of four words
}

impl CommitMask{
    pub closed spec fn view(&self) -> Set<int> {
        Set::new(|i: int| 0 <= i < 512
            && is_bit_set(self.mask[(i / 64) / 4][(i / 64) % 4], (i % 64) as usize))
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
            &&& is_bit_set(self.mask[a / 4][a % 4], b)
        }),
        forall|a: int, b: usize| 0 <= a < 8 && b < 64 && is_bit_set(self.mask[a / 4][a % 4], b)
            ==> #[trigger] self@.contains(a * 64 + b),
	{
		unimplemented!()
	}

    pub fn any_set(&self, other: &CommitMask) -> (res: bool)
        ensures res == !self@.disjoint(other@)
    {
        proof { self.lemma_view(); other.lemma_view(); lemma_is_bit_set(); }
        let mut i = 0;
        while i < 8
            invariant
                i <= 8,
                forall|a: int| 0 <= a < i ==> #[trigger] self.mask[a / 4][a % 4] & other.mask[a / 4][a % 4] == 0,
        {
            if self.mask[i / 4][i % 4] & other.mask[i / 4][i % 4] != 0 {
                proof {
                    let b = lemma_obtain_bit_index_1(self.mask[(i as int) / 4][(i as int) % 4] & other.mask[(i as int) / 4][(i as int) % 4]);
                    assert(is_bit_set(self.mask[(i as int) / 4][(i as int) % 4] & other.mask[(i as int) / 4][(i as int) % 4], b));
                    lemma_is_bit_set();
                    assert(is_bit_set(self.mask[(i as int) / 4][(i as int) % 4], b) && is_bit_set(other.mask[(i as int) / 4][(i as int) % 4], b));
                    self.lemma_view();
                    other.lemma_view();
                    assert(self@.contains(i as int * 64 + b));
                    assert(other@.contains(i as int * 64 + b));
                    assert(!self@.disjoint(other@));
                }
                return true;
            }
            i += 1;
        }
        proof {
            assert forall|x: int| self@.contains(x) && other@.contains(x) implies false by {
                reveal(CommitMask::view);
                assert(0 <= x < 512);
                let a = x / 64;
                let b = (x % 64) as usize;
                assert(0 <= a < 8);
                assert(is_bit_set(self.mask[a / 4][a % 4], b));
                assert(is_bit_set(other.mask[a / 4][a % 4], b));
                assert(self.mask[a / 4][a % 4] & other.mask[a / 4][a % 4] == 0);
            }
            assert(self@.disjoint(other@));
        }
        return false;
    }
}

}
