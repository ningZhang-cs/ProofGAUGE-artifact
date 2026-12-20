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
    proof_from_false() // TODO - replace with correct value
}

} // verus!
