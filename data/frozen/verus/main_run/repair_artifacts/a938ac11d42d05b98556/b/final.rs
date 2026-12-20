use vstd::prelude::*;
fn main() {}
verus! {

proof fn earliest_mismatch<A>(s1: Seq<A>, s2: Seq<A>, i: int) -> (result: int)
    requires
        0 <= i < s1.len(),
        s1[i] != s2[i],
    ensures
        0 <= result < s1.len(),
        s1[result] != s2[result],
        forall|j: int| 0 <= j < result ==> s1[j] == s2[j],
    decreases i,
{
    if exists|j: int| 0 <= j < i && s1[j] != s2[j] {
        let j = choose|j: int| 0 <= j < i && s1[j] != s2[j];
        earliest_mismatch(s1, s2, j)
    } else {
        i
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
            assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            }
            assert(s1 =~= s2);
        }
    }
    let i = choose|i: int| 0 <= i < s1.len() && s1[i] != s2[i];
    earliest_mismatch(s1, s2, i)
}

} // verus!
