use vstd::prelude::*;
fn main() {}
verus! {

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
    let i = choose|i: int| 0 <= i < s1.len() && s1[i] != s2[i];
    first_difference(s1, s2, i)
}

proof fn first_difference<A>(s1: Seq<A>, s2: Seq<A>, i: int) -> (r: int)
    requires 0 <= i < s1.len(), s1.len() == s2.len(), s1[i] != s2[i],
    ensures 0 <= r < s1.len(), s1[r] != s2[r],
        forall|j: int| 0 <= j < r ==> s1[j] == s2[j],
    decreases i,
{
    if exists|j: int| 0 <= j < i && s1[j] != s2[j] {
        let j = choose|j: int| 0 <= j < i && s1[j] != s2[j];
        first_difference(s1, s2, j)
    } else { i }
}

} // verus!
