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
}

}
