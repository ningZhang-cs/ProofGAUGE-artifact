use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn some_differing_index_for_unequal_seqs<A>(s1: Seq<A>, s2: Seq<A>) -> (i: int)
    requires
        s1 != s2,
    ensures
        0 <= i,
        i < s1.len() || i < s2.len(),
        i >= s1.len() || i >= s2.len() || s1[i] != s2[i],
{
    proof_from_false() // TODO - replace with correct value
}

} // verus!
