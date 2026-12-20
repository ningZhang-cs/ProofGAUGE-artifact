use vstd::prelude::*;
fn main() {}
verus! {
pub open spec fn nat_window(start: nat, n: nat) -> Set<nat> {
    Set::new(|i: nat| start <= i && i < start + n)
}
pub proof fn lemma_set_of_first_n_nat_is_finite(start: nat, n: nat)
    ensures nat_window(start, n).finite()
    decreases n
{
}
}
