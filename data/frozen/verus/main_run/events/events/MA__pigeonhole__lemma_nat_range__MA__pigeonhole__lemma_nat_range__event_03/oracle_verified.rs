use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn set_nat_range(lo: nat, hi: nat) -> Set<nat> {
    Set::new(|i: nat| lo <= i && i < hi)
}

pub proof fn lemma_nat_range(lo: nat, hi: nat)
    ensures
        set_nat_range(lo, hi).finite(),
        set_nat_range(lo, hi).len() == if lo <= hi { (hi - lo) as nat } else { 0 },
    decreases hi,
{
    if hi <= lo {
        assert(set_nat_range(lo, hi) == Set::<nat>::empty());
    } else {
        let prev = (hi - 1) as nat;
        lemma_nat_range(lo, prev);
        assert(set_nat_range(lo, hi) == set_nat_range(lo, prev).insert(prev));
        assert(!set_nat_range(lo, prev).contains(prev));
    }
}

}
