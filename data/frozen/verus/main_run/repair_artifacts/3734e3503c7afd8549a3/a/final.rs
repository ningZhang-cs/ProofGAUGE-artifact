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
    mask: [[usize; 4]; 2],     // two banks of four words
}

impl CommitMask{

    pub closed spec fn view(&self) -> Set<int> {
        Set::new(|t: (int, usize)|
                 0 <= t.0 < 8 && t.1 < 64
                 && is_bit_set(self.mask[(t.0) / 4][(t.0) % 4], t.1)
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
            &&& is_bit_set(self.mask[(a) / 4][(a) % 4], b)
        }),
        forall|a: int, b: usize| 0 <= a < 8 && b < 64 && is_bit_set(self.mask[(a) / 4][(a) % 4], b)
            ==> #[trigger] self@.contains(a * 64 + b),
	{
		unimplemented!()
	}

    pub fn all_set(&self, other: &CommitMask) -> (res: bool)
        ensures res == other@.subset_of(self@)
    {
        let mut i = 0;
        while i < 8
            invariant
                0 <= i <= 8,
                forall|j: int| 0 <= j < i ==> #[trigger] self.mask[(j) / 4][(j) % 4] & other.mask[(j) / 4][(j) % 4] == other.mask[(j) / 4][(j) % 4],
        {
            if self.mask[(i) / 4][(i) % 4] & other.mask[(i) / 4][(i) % 4] != other.mask[(i) / 4][(i) % 4] {
                proof {
                    lemma_is_bit_set();
                    self.lemma_view();
                    other.lemma_view();
                    let bit = lemma_obtain_bit_index_3(self.mask[(i as int) / 4][(i as int) % 4], other.mask[(i as int) / 4][(i as int) % 4]);
                    let x = i as int * 64 + bit as int;
                    assert(other@.contains(x));
                    assert(x / 64 == i as int);
                    assert(x % 64 == bit as int);
                    assert(!self@.contains(x));
                    assert(!other@.subset_of(self@));
                }
                return false;
            }
            i = i + 1;
        }
        proof {
            lemma_is_bit_set();
            self.lemma_view();
            other.lemma_view();
            assert forall|x: int| other@.contains(x) implies self@.contains(x) by {
                reveal(CommitMask::view);
                let t = choose|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64
                    && is_bit_set(other.mask[(t.0) / 4][(t.0) % 4], t.1) && t.0 * 64 + t.1 == x;
                assert(is_bit_set(self.mask[(t.0) / 4][(t.0) % 4] & other.mask[(t.0) / 4][(t.0) % 4], t.1));
                assert(is_bit_set(self.mask[(t.0) / 4][(t.0) % 4], t.1));
            }
            assert(other@.subset_of(self@));
        }
        return true;
    }
}

}
