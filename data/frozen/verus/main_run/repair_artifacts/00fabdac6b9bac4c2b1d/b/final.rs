use vstd::prelude::*;

fn main() {}

verus!{

proof fn bound_set(s: Set<nat>) -> (r: nat)
    requires s.finite(),
    ensures forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
    decreases s.len(),
{
    if s == Set::<nat>::empty() {
        0
    } else {
        assert(exists|x: nat| s.contains(x)) by {
            if !(exists|x: nat| s.contains(x)) {
                assert(s =~= Set::<nat>::empty());
            }
        }
        let a = s.choose();
        assert(s.contains(a));
        vstd::set::axiom_set_remove_finite(s, a);
        vstd::set::axiom_set_remove_len(s, a);
        let b = bound_set(s.remove(a));
        if a > b { a } else { b }
    }
}

fn max_of_set(values: &Vec<u64>) -> (r: u64)
    requires values.len() > 0,
    ensures
        forall|i: int| 0 <= i < values.len() ==> values[i] <= r,
        exists|i: int| 0 <= i < values.len() && values[i] == r,
{
    let mut result = values[0];
    let mut i: usize = 1;
    while i < values.len()
        invariant
            1 <= i <= values.len(),
            forall|j: int| 0 <= j < i ==> values[j] <= result,
            exists|j: int| 0 <= j < i && values[j] == result,
        decreases values.len() - i,
    {
        if values[i] > result { result = values[i]; }
        i += 1;
    }
    result
}

}
