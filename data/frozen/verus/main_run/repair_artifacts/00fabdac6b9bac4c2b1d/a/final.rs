use vstd::prelude::*;

fn main() {}

verus!{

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

proof fn max_of_set_helper(s: Set<nat>) -> (r: nat)
    requires s.finite(),
    ensures forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
    decreases s.len(),
{
    if s.len() == 0 {
        s.lemma_len0_is_empty();
        0
    } else {
        let a = s.choose();
        vstd::set::axiom_set_choose_len(s);
        vstd::set::axiom_set_remove_len(s, a);
        let m = max_of_set_helper(s.remove(a));
        if a >= m { a } else { m }
    }
}

}
