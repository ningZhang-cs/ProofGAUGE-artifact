use vstd::prelude::*;
fn main() {}
verus! {
pub proof fn lemma_set_of_first_n_nat_is_finite(n: nat)
    ensures Set::new(|i: nat| i < n).finite(), Set::new(|i: nat| i < n).len() <= n
    decreases n
{
    if n == 0 {
        assert(Set::new(|i: nat| i < n) =~= Set::<nat>::empty());
    } else {
        lemma_set_of_first_n_nat_is_finite((n - 1) as nat);
        let prev = Set::new(|i: nat| i < (n - 1) as nat);
        assert(Set::new(|i: nat| i < n) =~= prev.insert((n - 1) as nat));
        assert(!prev.contains((n - 1) as nat));
    }
}
pub fn prefix_indices(n: u64) -> (indices: Vec<u64>)
    ensures indices@.len() == n as nat,
        forall|j: int| 0 <= j < indices@.len() ==> indices@[j] == j,
        Set::new(|i: nat| i < n as nat).finite(),
        Set::new(|i: nat| i < n as nat).len() <= indices@.len()
{
    let mut indices = Vec::new();
    let mut i: u64 = 0;
    while i < n
        invariant i <= n, indices@.len() == i as nat,
            forall|j: int| 0 <= j < indices@.len() ==> indices@[j] == j
        decreases n - i
    {
        indices.push(i);
        i = i + 1;
    }
    proof { lemma_set_of_first_n_nat_is_finite(n as nat); }
    indices
}
}
