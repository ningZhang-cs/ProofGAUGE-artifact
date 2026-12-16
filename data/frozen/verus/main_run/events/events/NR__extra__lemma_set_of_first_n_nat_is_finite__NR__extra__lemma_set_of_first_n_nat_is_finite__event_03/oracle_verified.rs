use vstd::prelude::*;
fn main() {}
verus! {
pub proof fn lemma_set_of_first_n_nat_is_finite(n: nat)
    ensures Set::new(|i: nat| i < n).finite(), Set::new(|i: nat| i <= n).finite()
    decreases n
{
    if n == 0 {
        assert(Set::new(|i: nat| i < n) =~= Set::<nat>::empty());
        assert(Set::new(|i: nat| i <= n) =~= Set::<nat>::empty().insert(0));
    } else {
        lemma_set_of_first_n_nat_is_finite((n - 1) as nat);
        let prev = Set::new(|i: nat| i <= (n - 1) as nat);
        assert(Set::new(|i: nat| i < n) =~= prev);
        assert(Set::new(|i: nat| i <= n) =~= prev.insert(n));
    }
}
}
