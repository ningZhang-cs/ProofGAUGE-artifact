use vstd::prelude::*;


fn main(){}

verus! {
global size_of usize == 8;

	#[verifier::external_body]
proof fn lemma_map_distribute_auto<S,T>()
    ensures forall|s1: Set<S>, s2: Set<S>, f: spec_fn(S) -> T| s1.union(s2).map(f) == #[trigger] s1.map(f).union(s2.map(f))
	{
		unimplemented!()
	}


#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}

pub struct CommitMask {
    mask: [usize; 8],     // size = COMMIT_MASK_FIELD_COUNT
}

impl CommitMask{

    pub closed spec fn view(&self) -> Set<int> {
        Set::new(|x: int| exists|t: (int, usize)|
                 0 <= t.0 < 8 && t.1 < 64
                 && is_bit_set(self.mask[t.0], t.1)
                 && x == t.0 * 64 + t.1)
    }

    proof fn lemma_change_one_entry(&self, other: &Self, i: int)
        requires
            0 <= i < 8,
            self.mask[i] == 0,
            forall|j: int| 0 <= j < i ==> other.mask[j] == self.mask[j],
            forall|j: int| i < j < 8 ==> other.mask[j] == self.mask[j],
        ensures
            other@ == self@.union(Set::new(|b: usize| b < 64 && is_bit_set(other.mask[i], b)).map(|b: usize| 64 * i + b)),
    {
        let f = |t: (int, usize)| t.0 * 64 + t.1;
        let old = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1));
        let new = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(other.mask[t.0], t.1));
        let added = Set::new(|t: (int, usize)| t.0 == i && t.1 < 64 && is_bit_set(other.mask[i], t.1));
        assert forall|b: usize| b < 64 implies !is_bit_set(0, b) by {
            reveal(is_bit_set);
            assert((0usize & (1usize << b)) == 0) by (bit_vector) requires b < 64;
            assert((1usize << b) != 0) by (bit_vector) requires b < 64;
        }
        assert(new =~= old.union(added));
        lemma_map_distribute_auto::<(int, usize), int>();
        let bits = Set::new(|b: usize| b < 64 && is_bit_set(other.mask[i], b));
        assert(added.map(f) =~= bits.map(|b: usize| 64 * i + b)) by {
            assert forall|x: int| added.map(f).contains(x) implies bits.map(|b: usize| 64 * i + b).contains(x) by {
                let t = choose|t: (int, usize)| added.contains(t) && f(t) == x;
                assert(bits.contains(t.1));
            }
            assert forall|x: int| bits.map(|b: usize| 64 * i + b).contains(x) implies added.map(f).contains(x) by {
                let b = choose|b: usize| bits.contains(b) && 64 * i + b == x;
                assert(added.contains((i,b)));
            }
        }
        assert forall|x: int| self@.contains(x) implies old.map(f).contains(x) by {
            let t = choose|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1) && x == t.0 * 64 + t.1;
            assert(old.contains(t) && f(t) == x);
        }
        assert forall|x: int| old.map(f).contains(x) implies self@.contains(x) by {
            let t = choose|t: (int, usize)| old.contains(t) && f(t) == x;
            assert(exists|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1) && x == t.0 * 64 + t.1);
        }
        assert forall|x: int| other@.contains(x) implies new.map(f).contains(x) by {
            let t = choose|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(other.mask[t.0], t.1) && x == t.0 * 64 + t.1;
            assert(new.contains(t) && f(t) == x);
        }
        assert forall|x: int| new.map(f).contains(x) implies other@.contains(x) by {
            let t = choose|t: (int, usize)| new.contains(t) && f(t) == x;
            assert(exists|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(other.mask[t.0], t.1) && x == t.0 * 64 + t.1);
        }
        assert(self@ =~= old.map(f));
        assert(other@ =~= new.map(f));
    }
}

}
