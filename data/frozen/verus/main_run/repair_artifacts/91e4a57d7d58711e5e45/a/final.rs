use vstd::prelude::*;
fn main() {}
verus! {

// A mismatch is represented by its position and the prefix shared before it.
pub struct SeqMismatch<A> {
    pub index: int,
    pub common_prefix: Seq<A>,
}

proof fn first_mismatch<A>(s1: Seq<A>, s2: Seq<A>, bound: int) -> (i: int)
    requires
        s1.len() == s2.len(),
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
        first_mismatch(s1, s2, j)
    } else {
        bound
    }
}

pub proof fn some_differing_index_for_unequal_seqs<A>(s1: Seq<A>, s2: Seq<A>) -> (m: SeqMismatch<A>)
    requires
        s1 != s2,
        s1.len() == s2.len(),
    ensures
        0 <= m.index < s1.len(),
        s1[m.index] != s2[m.index],
        m.common_prefix == s1.subrange(0, m.index),
        m.common_prefix == s2.subrange(0, m.index),
{
    assert(exists|i: int| 0 <= i < s1.len() && s1[i] != s2[i]) by {
        if !(exists|i: int| 0 <= i < s1.len() && s1[i] != s2[i]) {
            assert(s1 =~= s2);
        }
    }
    let bound = choose|i: int| 0 <= i < s1.len() && s1[i] != s2[i];
    let i = first_mismatch(s1, s2, bound);
    assert(s1.subrange(0, i) =~= s2.subrange(0, i));
    SeqMismatch { index: i, common_prefix: s1.subrange(0, i) }
}

} // verus!
