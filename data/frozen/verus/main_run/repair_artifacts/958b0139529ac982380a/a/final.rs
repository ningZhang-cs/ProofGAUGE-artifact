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
        Set::new(|t: (int, usize)|
                 0 <= t.0 < 8 && t.1 < 64
                 && is_bit_set(self.mask[t.0], t.1)
        ).map(|t: (int, usize)| t.0 * 64 + t.1)
    }

    proof fn lemma_view(&self)
        ensures
        forall|i: int| self@.contains(i) ==> 0 <= i < 512,
        forall|i: int| 0 <= i < 512 ==>
            (#[trigger] self@.contains(i) <==> is_bit_set(self.mask[i / 64], (i % 64) as usize)),
        (forall|i: int| self@.contains(i) ==> {
            let a = i / usize::BITS as int;
            let b = (i % usize::BITS as int) as usize;
            &&& 0 <= a < 8
            &&& b < 64
            &&& a * 64 + b == i
            &&& is_bit_set(self.mask[a], b)
        }),
        forall|a: int, b: usize| 0 <= a < 8 && b < 64 && is_bit_set(self.mask[a], b)
            ==> #[trigger] self@.contains(a * 64 + b),
    {
        let pairs = Set::new(|t: (int, usize)|
            0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1));
        assert forall|a: int, b: usize| 0 <= a < 8 && b < 64 && is_bit_set(self.mask[a], b)
            implies #[trigger] self@.contains(a * 64 + b) by {
            assert(pairs.contains((a, b)));
            assert(exists|t: (int, usize)| pairs.contains(t) && a * 64 + b == t.0 * 64 + t.1) by {
                assert(pairs.contains((a, b)) && a * 64 + b == (a, b).0 * 64 + (a, b).1);
            }
        }
        assert forall|i: int| self@.contains(i) implies {
            let a = i / usize::BITS as int;
            let b = (i % usize::BITS as int) as usize;
            a * 64 + b == i && is_bit_set(self.mask[a], b)
        } by {
            let t = choose|t: (int, usize)| pairs.contains(t) && i == t.0 * 64 + t.1;
            assert(0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1));
            assert(i / 64 == t.0);
            assert(i % 64 == t.1 as int);
        }
        assert forall|i: int| 0 <= i < 512 implies
            (#[trigger] self@.contains(i) <==> is_bit_set(self.mask[i / 64], (i % 64) as usize)) by {
            let a = i / 64;
            let b = (i % 64) as usize;
            assert(0 <= a < 8 && b < 64);
            assert(a * 64 + b == i);
            if is_bit_set(self.mask[a], b) {
                assert(self@.contains(a * 64 + b));
            }
        }
    }
}

}
