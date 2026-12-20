use vstd::prelude::*;
fn main() {}
verus! {
pub open spec fn set_nat_range(lo: nat, hi: nat) -> Set<nat> {
    Set::new(|i: nat| lo <= i && i < hi)
}
pub proof fn lemma_nat_range(lo: nat, hi: nat, cap: nat)
    requires lo <= hi,
    ensures
        set_nat_range(lo, hi).finite(),
        set_nat_range(lo, hi).len() == hi - lo,
        set_nat_range(lo, if lo + cap < hi { (lo + cap) as nat } else { hi }).len()
            == if cap < hi - lo { cap } else { (hi - lo) as nat },
    decreases hi - lo,
{
    if lo == hi {
        assert(set_nat_range(lo, hi) == Set::<nat>::empty());
    } else {
        let prev = (hi - 1) as nat;
        lemma_nat_range(lo, prev, cap);
        assert(set_nat_range(lo, hi) == set_nat_range(lo, prev).insert(prev));
        assert(!set_nat_range(lo, prev).contains(prev));
        if lo + cap < hi {
            lemma_nat_range(lo, (lo + cap) as nat, cap);
        }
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
