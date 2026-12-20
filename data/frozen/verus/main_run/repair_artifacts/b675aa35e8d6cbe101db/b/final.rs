use vstd::prelude::*;
fn main() {}
verus! {

pub fn do_vec_u8s_match(e1: &Vec<u8>, e2: &Vec<u8>) -> (result: (bool, usize))
    ensures
        result.0 == (e1@ == e2@),
        result.0 ==> result.1 == e1@.len(),
        !result.0 ==> result.1 <= e1@.len() && result.1 <= e2@.len(),
        !result.0 ==> forall|j: int| 0 <= j < result.1 ==> e1@[j] == e2@[j],
        !result.0 && result.1 < e1@.len() && result.1 < e2@.len()
            ==> e1@[result.1 as int] != e2@[result.1 as int],
        !result.0 && (result.1 == e1@.len() || result.1 == e2@.len())
            ==> e1@.len() != e2@.len(),
{
    let mut i: usize = 0;
    while i < e1.len() && i < e2.len()
        invariant
            i <= e1@.len(),
            i <= e2@.len(),
            forall|j: int| 0 <= j < i ==> e1@[j] == e2@[j],
        decreases e1.len() - i
    {
        if e1[i] != e2[i] {
            return (false, i);
        }
        i += 1;
    }
    if e1.len() != e2.len() {
        return (false, i);
    }
    proof {
        assert(e1@ =~= e2@);
    }
    (true, i)
}

} // verus!
