use vstd::prelude::*;


fn main(){}

verus! {

// Build the half-open range by adding its largest element at each step.
pub open spec fn set_nat_range(lo: nat, hi: nat) -> Set<nat>
    decreases hi,
{
    if hi <= lo {
        Set::empty()
    } else {
        set_nat_range(lo, (hi - 1) as nat).insert((hi - 1) as nat)
    }
}

proof fn lemma_range_membership(lo: nat, hi: nat, x: nat)
    ensures
        set_nat_range(lo, hi).contains(x) <==> lo <= x && x < hi,
    decreases hi,
{
    if hi > lo {
        lemma_range_membership(lo, (hi - 1) as nat, x);
    }
}

pub proof fn lemma_nat_range(lo: nat, hi: nat)
    requires
        lo <= hi,
    ensures
        set_nat_range(lo, hi).finite(),
        set_nat_range(lo, hi).len() == hi - lo,
    decreases hi,
{
    if hi > lo {
        let prev = (hi - 1) as nat;
        lemma_nat_range(lo, prev);
        lemma_range_membership(lo, prev, prev);
        assert(!set_nat_range(lo, prev).contains(prev));
    }
}

}
