use vstd::prelude::*;


fn main(){}

verus! {
    global size_of usize==8;

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}


pub struct CommitMask {
    mask: [usize; 8],     // size = COMMIT_MASK_FIELD_COUNT
}

impl CommitMask{

    pub closed spec fn view(&self) -> Set<int> {
        Set::new(|i: int|
            0 <= i < 512 && is_bit_set(self.mask[i / 64], (i % 64) as usize)
        )
    }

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
        assert forall|i: int| self@.contains(i) implies {
            let a = i / usize::BITS as int;
            let b = (i % usize::BITS as int) as usize;
            &&& a * 64 + b == i
            &&& is_bit_set(self.mask[a], b)
        } by {
            assert(0 <= i < 512);
            assert(usize::BITS == 64);
            assert(0 <= i % 64 < 64);
            assert(i == (i / 64) * 64 + i % 64);
        }
        assert forall|a: int, b: usize| 0 <= a < 8 && b < 64 && is_bit_set(self.mask[a], b)
            implies #[trigger] self@.contains(a * 64 + b) by {
            let i = a * 64 + b;
            assert(0 <= i < 512);
            assert(i / 64 == a);
            assert(i % 64 == b);
        }
    }
}

}
