use vstd::prelude::*;
fn main() {}
verus! {

proof fn first_mismatch_bounded<A>(s1: Seq<A>, s2: Seq<A>, bound: int) -> (i: int)
    requires
        0 <= bound < s1.len(),
        s1[bound] != s2[bound],
    ensures
        0 <= i <= bound,
        s1[i] != s2[i],
        forall|j: int| 0 <= j < i ==> s1[j] == s2[j],
    decreases bound,
{
    if exists|j: int| 0 <= j < bound && s1[j] != s2[j] {
        let j = choose|j: int| 0 <= j < bound && s1[j] != s2[j];
        first_mismatch_bounded(s1, s2, j)
    } else {
        bound
    }
}

pub proof fn some_differing_index_for_unequal_seqs<A>(s1: Seq<A>, s2: Seq<A>) -> (i: int)
    requires
        s1 != s2,
        s1.len() == s2.len(),
    ensures
        0 <= i < s1.len(),
        s1[i] != s2[i],
        forall|j: int| 0 <= j < i ==> s1[j] == s2[j],
{
    assert(exists|i: int| 0 <= i < s1.len() && s1[i] != s2[i]) by {
        if !(exists|i: int| 0 <= i < s1.len() && s1[i] != s2[i]) {
            assert(s1 =~= s2);
        }
    }
    let witness = choose|i: int| 0 <= i < s1.len() && s1[i] != s2[i];
    first_mismatch_bounded(s1, s2, witness)
}

} // verus!
