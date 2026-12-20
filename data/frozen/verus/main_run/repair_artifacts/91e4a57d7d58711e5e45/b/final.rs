use vstd::prelude::*;
fn main() {}
verus! {

// A mismatch is represented by its position and the prefix shared before it.
pub struct SeqMismatch<A> {
    pub index: int,
    pub common_prefix: Seq<A>,
}

proof fn first_mismatch_at_or_before<A>(s1: Seq<A>, s2: Seq<A>, bound: int) -> (index: int)
    requires
        0 <= bound < s1.len(),
        s1.len() == s2.len(),
        s1[bound] != s2[bound],
    ensures
        0 <= index <= bound,
        s1[index] != s2[index],
        forall|i: int| 0 <= i < index ==> s1[i] == s2[i],
    decreases bound,
{
    if exists|i: int| 0 <= i < bound && s1[i] != s2[i] {
        let earlier = choose|i: int| 0 <= i < bound && s1[i] != s2[i];
        first_mismatch_at_or_before(s1, s2, earlier)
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
            assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            }
            assert(s1 =~= s2);
        }
    }
    let bound = choose|i: int| 0 <= i < s1.len() && s1[i] != s2[i];
    let index = first_mismatch_at_or_before(s1, s2, bound);
    assert(s1.subrange(0, index) =~= s2.subrange(0, index));
    SeqMismatch { index, common_prefix: s1.subrange(0, index) }
}

} // verus!
