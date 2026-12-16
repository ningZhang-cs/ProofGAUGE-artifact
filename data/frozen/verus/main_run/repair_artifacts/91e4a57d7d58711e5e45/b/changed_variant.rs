use vstd::prelude::*;
fn main() {}
verus! {

// A mismatch is represented by its position and the prefix shared before it.
pub struct SeqMismatch<A> {
    pub index: int,
    pub common_prefix: Seq<A>,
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
    choose|i: int| 0 <= i < s1.len() && s1[i] != s2[i]
}

} // verus!
