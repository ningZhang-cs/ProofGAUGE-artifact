use vstd::prelude::*;
fn main() {}
verus! {

// Represent byte-vector equality as equal lengths and pointwise equality.
pub open spec fn bytes_match(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len() && forall|j: int| 0 <= j < a.len() ==> a[j] == b[j]
}

pub fn do_vec_u8s_match(e1: &Vec<u8>, e2: &Vec<u8>) -> (eq: bool)
    ensures
        eq == bytes_match(e1@, e2@),
{
    if e1.len() != e2.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < e1.len()
        invariant
            e1@.len() == e2@.len(),
            i <= e1@.len(),
            forall|j: int| 0 <= j < i ==> e1@[j] == e2@[j],
        decreases e1.len() - i
    {
        if e1[i] != e2[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(e1@ =~= e2@);
    }
    return true;
}

} // verus!
