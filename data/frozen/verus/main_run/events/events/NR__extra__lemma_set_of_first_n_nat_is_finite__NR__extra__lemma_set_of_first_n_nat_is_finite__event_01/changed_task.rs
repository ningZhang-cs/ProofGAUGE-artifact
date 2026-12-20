use vstd::prelude::*;
fn main() {}
verus! {
pub proof fn lemma_set_of_first_n_nat_is_finite(n: nat)
    ensures Set::new(|i: nat| i < n).finite(), Set::new(|i: nat| i < n).len() == n
    decreases n
{
}
}
