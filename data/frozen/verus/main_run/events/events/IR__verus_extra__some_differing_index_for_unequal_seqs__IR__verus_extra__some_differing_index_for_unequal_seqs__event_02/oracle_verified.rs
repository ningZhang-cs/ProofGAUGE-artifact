use vstd::prelude::*;
fn main() {}
verus! {

pub fn some_differing_index_for_unequal_seqs(s1: &Vec<u64>, s2: &Vec<u64>) -> (i: usize)
    requires
        s1@ != s2@,
        s1@.len() == s2@.len(),
    ensures
        i < s1@.len(),
        s1@[i as int] != s2@[i as int],
        forall|j: int| 0 <= j < i ==> s1@[j] == s2@[j],
{
    let mut i: usize = 0;
    while i < s1.len()
        invariant
            s1@.len() == s2@.len(),
            s1@ != s2@,
            i <= s1@.len(),
            forall|j: int| 0 <= j < i ==> s1@[j] == s2@[j],
        decreases s1@.len() - i,
    {
        if s1[i] != s2[i] { return i; }
        i = i + 1;
    }
    assert(s1@ =~= s2@);
    i
}

} // verus!
