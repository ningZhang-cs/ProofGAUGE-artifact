use vstd::prelude::*;

fn main() {}

verus!{

// File: extra.rs
pub proof fn lemma_set_of_first_n_nat_is_finite( n: nat, )
    ensures Set::new(|i: nat| i < n).finite(), Set::new(|i: nat| i < n).len() == n
    decreases n
{   
    <nat as vstd::set_lib::FiniteRange>::range_properties(0, n);
    assert(Set::new(|i: nat| i < n) =~= <nat as vstd::set_lib::FiniteRange>::range_set(0, n));
}


}
