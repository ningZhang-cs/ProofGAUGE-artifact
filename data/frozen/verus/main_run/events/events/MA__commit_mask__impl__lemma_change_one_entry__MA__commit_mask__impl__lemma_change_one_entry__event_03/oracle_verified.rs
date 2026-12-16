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
        Set::new(|t: (int, usize)|
                 0 <= t.0 < 8 && t.1 < 64
                 && is_bit_set(self.mask[t.0], t.1)
        ).map(|t: (int, usize)| t.0 * 64 + t.1)
    }

    proof fn lemma_change_one_entry(&self, other: &Self, i: int)
        requires
            0 <= i <= 8,
            i < 8 ==> self.mask[i] == 0,
            forall|j: int| 0 <= j < i ==> other.mask[j] == self.mask[j],
            forall|j: int| i < j < 8 ==> other.mask[j] == self.mask[j],
        ensures
            if i == 8 { other@ == self@ } else { other@ == self@.union(Set::new(|b: usize| b < 64 && is_bit_set(other.mask[i], b)).map(|b: usize| 64 * i + b)) },
    {
        if i == 8 {
            let a = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(self.mask[t.0], t.1));
            let b = Set::new(|t: (int, usize)| 0 <= t.0 < 8 && t.1 < 64 && is_bit_set(other.mask[t.0], t.1));
            assert(a =~= b);
            assert(self@ == a.map(|t: (int, usize)| t.0 * 64 + t.1));
            assert(other@ == b.map(|t: (int, usize)| t.0 * 64 + t.1));
        } else {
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
        }
    }
}

}
