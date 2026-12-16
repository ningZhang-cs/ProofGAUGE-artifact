use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn set_nat_range(lo: nat, hi: nat) -> Set<nat> {
    Set::new(|i: nat| lo <= i && i < hi)
}

pub proof fn lemma_nat_range(lo: nat, mid: nat, hi: nat)
    requires lo <= mid, mid <= hi,
    ensures
        set_nat_range(lo, hi).finite(),
        set_nat_range(lo, hi).len() == hi - lo,
        set_nat_range(lo, hi) == set_nat_range(lo, mid).union(set_nat_range(mid, hi)),
        set_nat_range(lo, mid).disjoint(set_nat_range(mid, hi)),
    decreases hi - lo,
{
    if lo == hi {
        assert(set_nat_range(lo, hi) == Set::<nat>::empty());
    } else {
        let prev = (hi - 1) as nat;
        lemma_nat_range(lo, lo, prev);
        assert(set_nat_range(lo, hi) == set_nat_range(lo, prev).insert(prev));
        assert(!set_nat_range(lo, prev).contains(prev));
    }
    assert(set_nat_range(lo, hi) == set_nat_range(lo, mid).union(set_nat_range(mid, hi)));
    assert(set_nat_range(lo, mid).disjoint(set_nat_range(mid, hi)));
}

}
