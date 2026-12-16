#![verifier::exec_allows_no_decreases_clause]
use vstd::prelude::*;


fn main(){}

verus! {

global size_of usize == 8;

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
    mask: [usize; 16],
}

impl CommitMask{
    pub closed spec fn view(&self) -> Set<int> {
        Set::new(|t: (int, usize)|
                 0 <= t.0 < 16 && t.1 < 32
                 && is_bit_set(self.mask[t.0], t.1)
        ).map(|t: (int, usize)| t.0 * 32 + t.1)
    }

    #[verifier::external_body]
    proof fn lemma_view(&self)
        ensures
        // forall|i: int| self@.contains(i) ==> i < 512,
        // TODO: this isn't currently used but probably will need it (-> check later)
        (forall|i: int| self@.contains(i) ==> {
            let a = i / 32;
            let b = (i % 32) as usize;
            &&& a * 32 + b == i
            &&& is_bit_set(self.mask[a], b)
        }),
        forall|a: int, b: usize| 0 <= a < 16 && b < 32 && is_bit_set(self.mask[a], b)
            ==> #[trigger] self@.contains(a * 32 + b),
	{
		unimplemented!()
	}

    pub fn create_empty(&mut self)
        ensures self@ == Set::<int>::empty(),
    {
        proof { lemma_is_bit_set(); }
        let mut i: usize = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                forall|j: int| 0 <= j < i ==> self.mask[j] == 0,
        {
            self.mask.set(i, 0);
            i += 1;
        }
        proof {
            reveal(CommitMask::view);
            assert forall|x: int| self@.contains(x) implies false by {
                let t = choose|t: (int, usize)|
                    0 <= t.0 < 16 && t.1 < 32 && is_bit_set(self.mask[t.0], t.1)
                    && t.0 * 32 + t.1 == x;
                assert(self.mask[t.0] == 0);
                assert(!is_bit_set(0, t.1));
            }
            assert(self@ == Set::<int>::empty());
        }
    }

}

}
