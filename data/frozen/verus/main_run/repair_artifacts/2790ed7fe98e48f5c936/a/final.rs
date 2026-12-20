use vstd::prelude::*;

fn main() {}

verus!{

// File: extra.rs
pub proof fn lemma_set_of_first_n_nat_is_finite( n: nat, )
    ensures Set::new(|i: nat| i < n).finite(), Set::new(|i: nat| i < n).len() == n
    decreases n
{   
    if n == 0 {
        assert(Set::new(|i: nat| i < n) =~= Set::<nat>::empty());
    } else {
        let prev = (n - 1) as nat;
        lemma_set_of_first_n_nat_is_finite(prev);
        let s = Set::new(|i: nat| i < prev);
        assert(!s.contains(prev));
        assert(Set::new(|i: nat| i < n) =~= s.insert(prev));
    }
}


}
