use vstd::prelude::*;


fn main(){}

verus! {

pub open spec fn set_nat_range(lo: nat, hi: nat) -> Set<nat> {
    Set::new(|i: nat| lo <= i && i < hi)
}

proof fn lemma_nat_range_aux(lo: nat, hi: nat)
    requires lo <= hi,
    ensures
        set_nat_range(lo, hi).finite(),
        set_nat_range(lo, hi).len() == hi - lo,
    decreases hi - lo,
{
    if lo == hi {
        assert(set_nat_range(lo, hi) =~= Set::<nat>::empty());
    } else {
        lemma_nat_range_aux(lo, (hi - 1) as nat);
        assert(set_nat_range(lo, (hi - 1) as nat).insert((hi - 1) as nat)
            =~= set_nat_range(lo, hi));
    }
}

pub proof fn lemma_nat_range(lo: nat, hi: nat, cap: nat)
    requires
        lo <= hi,
    ensures
        set_nat_range(lo, hi).finite(),
        set_nat_range(lo, hi).len() == hi - lo,
        set_nat_range(lo, if lo + cap < hi { (lo + cap) as nat } else { hi }).len()
            == if cap < hi - lo { cap } else { (hi - lo) as nat },
{
    lemma_nat_range_aux(lo, hi);
    if lo + cap < hi {
        lemma_nat_range_aux(lo, (lo + cap) as nat);
    }
}

// Count at most cap elements from an ordered machine-integer interval.
pub fn range_count(lo: u64, hi: u64, cap: u64) -> (count: u64)
    requires lo <= hi,
    ensures count as nat == set_nat_range(
        lo as nat,
        if (lo as nat) + (cap as nat) < hi as nat {
            ((lo as nat) + (cap as nat)) as nat
        } else { hi as nat }).len(),
{
    proof { lemma_nat_range(lo as nat, hi as nat, cap as nat); }
    let width = hi - lo;
    if cap < width { cap } else { width }
}

}
