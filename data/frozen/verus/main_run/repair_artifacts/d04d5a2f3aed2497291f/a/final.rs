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
        reveal(is_bit_set);
        let v = other.mask[i];
        assert forall|b: usize| is_bit_set(0, b) implies is_bit_set(other.mask[i], b) by {
            assert((0usize & (1usize << b) == (1usize << b)) ==>
                (v & (1usize << b) == (1usize << b))) by(bit_vector);
        }
        let a = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1));
        let o = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(other.mask[t.0], t.1));
        let row = Set::new(|t: (int, usize)| t.0 == i && t.1 < 64 && is_bit_set(other.mask[i], t.1));
        let bits = Set::new(|b: usize| b < 64 && is_bit_set(other.mask[i], b));
        let f = |t: (int, usize)| t.0 * 64 + t.1;
        let g = |b: usize| 64 * i + b;
        assert(o =~= a.union(row));
        assert forall|x: int| row.map(f).contains(x) <==> bits.map(g).contains(x) by {
            if row.map(f).contains(x) {
                let t = choose|t: (int, usize)| row.contains(t) && x == f(t);
                assert(bits.contains(t.1));
                assert(x == g(t.1));
            }
            if bits.map(g).contains(x) {
                let b = choose|b: usize| bits.contains(b) && x == g(b);
                assert(row.contains((i, b)));
                assert(x == f((i, b)));
            }
        }
        assert(row.map(f) =~= bits.map(g));
        lemma_map_distribute_auto::<(int, usize), int>();
        assert forall|x: int| other@.contains(x) <==> o.map(f).contains(x) by {
            if other@.contains(x) {
                let t = choose|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64
                    && is_bit_set(other.mask[t.0], t.1) && x == t.0 * 64 + t.1;
                assert(o.contains(t));
                assert(x == f(t));
            }
            if o.map(f).contains(x) {
                let t = choose|t: (int, usize)| o.contains(t) && x == f(t);
                assert(other@.contains(x));
            }
        }
        assert(other@ =~= o.map(f));
        assert forall|x: int| self@.contains(x) <==> a.map(f).contains(x) by {
            if self@.contains(x) {
                let t = choose|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64
                    && is_bit_set(self.mask[t.0], t.1) && x == t.0 * 64 + t.1;
                assert(a.contains(t));
                assert(x == f(t));
            }
            if a.map(f).contains(x) {
                let t = choose|t: (int, usize)| a.contains(t) && x == f(t);
                assert(self@.contains(x));
            }
        }
        assert(self@ =~= a.map(f));
    }
}

}
