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

pub proof fn lemma_nat_range(lo: nat, hi: nat)
    requires
        lo <= hi,
    ensures
        set_nat_range(lo, hi).finite(),
        set_nat_range(lo, hi).len() == hi - lo,
{
    lemma_nat_range_aux(lo, hi);
}

proof fn lemma_nat_range_aux(lo: nat, hi: nat)
    requires lo <= hi,
    ensures
        set_nat_range(lo, hi).finite(),
        set_nat_range(lo, hi).len() == hi - lo,
        forall|x: nat| #[trigger] set_nat_range(lo, hi).contains(x) ==> lo <= x && x < hi,
    decreases hi - lo,
{
    if lo == hi {
        assert(set_nat_range(lo, hi) =~= Set::<nat>::empty());
    } else {
        let prev = (hi - 1) as nat;
        lemma_nat_range_aux(lo, prev);
        assert(!set_nat_range(lo, prev).contains(prev));
        assert(set_nat_range(lo, prev).insert(prev) =~= set_nat_range(lo, hi));
    }
}

}
