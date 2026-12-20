use vstd::prelude::*;

fn main() {}

verus!{

// File: extra.rs
pub open spec fn nat_window(start: nat, n: nat) -> Set<nat> {
    Set::new(|i: nat| start <= i && i < start + n)
}

pub proof fn lemma_set_of_first_n_nat_is_finite(start: nat, n: nat)
    ensures nat_window(start, n).finite()
    decreases n
{   
    <nat as vstd::set_lib::FiniteRange>::range_properties(start, start + n);
    assert(nat_window(start, n) =~= <nat as vstd::set_lib::FiniteRange>::range_set(start, start + n));
}


}
