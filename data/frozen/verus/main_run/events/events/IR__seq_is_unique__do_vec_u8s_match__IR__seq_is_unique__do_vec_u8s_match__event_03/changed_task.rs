use vstd::prelude::*;
fn main() {}
verus! {

// Positions beyond the end denote the empty suffix.
pub open spec fn suffix_start(len: nat, start: nat) -> nat {
    if start < len { start } else { len }
}

pub fn do_vec_u8s_match(e1: &Vec<u8>, e2: &Vec<u8>, start: usize) -> (eq: bool)
    ensures
        eq == (e1@.skip(suffix_start(e1@.len(), start as nat) as int)
            == e2@.skip(suffix_start(e2@.len(), start as nat) as int)),
{
    let a = if start < e1.len() { start } else { e1.len() };
    let b = if start < e2.len() { start } else { e2.len() };
    if e1.len() - a != e2.len() - b { return false; }
    let mut i: usize = 0;
    while i < e1.len() - a
    {
        if e1[a + i] != e2[b + i] { return false; }
        i += 1;
    }
    true
}
} // verus!
