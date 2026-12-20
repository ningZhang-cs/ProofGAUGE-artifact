use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn ascii_fold(b: u8) -> u8 {
    if 65 <= b && b <= 90 { (b + 32) as u8 } else { b }
}

pub fn fold_byte(b: u8) -> (r: u8)
    ensures r == ascii_fold(b),
{
    if 65 <= b && b <= 90 { b + 32 } else { b }
}

pub fn do_vec_u8s_match(e1: &Vec<u8>, e2: &Vec<u8>) -> (eq: bool)
    ensures
        eq == (e1@.len() == e2@.len() &&
            forall|j: int| 0 <= j < e1@.len() ==> ascii_fold(e1@[j]) == ascii_fold(e2@[j])),
{
    if e1.len() != e2.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < e1.len()
        invariant
            e1.len() == e2.len(),
            i <= e1.len(),
            forall|j: int| 0 <= j < i ==> ascii_fold(e1@[j]) == ascii_fold(e2@[j]),
        decreases e1.len() - i,
    {
        if fold_byte(e1[i]) != fold_byte(e2[i]) {
            return false;
        }
        i += 1;
    }
    return true;
}

} // verus!
