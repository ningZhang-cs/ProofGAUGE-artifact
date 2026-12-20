use vstd::prelude::*;
fn main() {}
verus! {

// A mismatch is represented by its position and the prefix shared before it.
pub struct SeqMismatch<A> {
    pub index: int,
    pub common_prefix: Seq<A>,
}

proof fn first_difference_from<A>(s1: Seq<A>, s2: Seq<A>, start: int) -> (i: int)
    requires
        s1.len() == s2.len(),
        0 <= start <= s1.len(),
        exists|j: int| start <= j < s1.len() && s1[j] != s2[j],
    ensures
        start <= i < s1.len(),
        s1[i] != s2[i],
        forall|j: int| start <= j < i ==> s1[j] == s2[j],
    decreases s1.len() - start,
{
    if s1[start] != s2[start] {
        start
    } else {
        let j = choose|j: int| start <= j < s1.len() && s1[j] != s2[j];
        assert(start < j);
        first_difference_from(s1, s2, start + 1)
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
    assert(exists|j: int| 0 <= j < s1.len() && s1[j] != s2[j]) by {
        if !(exists|j: int| 0 <= j < s1.len() && s1[j] != s2[j]) {
            assert(s1 =~= s2);
        }
    }
    let i = first_difference_from(s1, s2, 0);
    assert(s1.subrange(0, i) =~= s2.subrange(0, i));
    SeqMismatch { index: i, common_prefix: s1.subrange(0, i) }
}

} // verus!
