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
    if s1.len() < s2.len() {
        s1.len() as int
    } else if s2.len() < s1.len() {
        s2.len() as int
    } else {
        assert(exists|i: int| 0 <= i < s1.len() && s1[i] != s2[i]) by {
            if !(exists|i: int| 0 <= i < s1.len() && s1[i] != s2[i]) {
                assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
                }
                assert(s1 =~= s2);
            }
        }
        choose|i: int| 0 <= i < s1.len() && s1[i] != s2[i]
    }
}

} // verus!
