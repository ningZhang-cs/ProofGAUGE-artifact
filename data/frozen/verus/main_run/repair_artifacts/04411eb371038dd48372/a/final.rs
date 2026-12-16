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
    proof { reveal(Seq::skip); }
    if e1.len() - a != e2.len() - b {
        proof {
            assert(e1@.skip(a as int).len() == e1.len() - a);
            assert(e2@.skip(b as int).len() == e2.len() - b);
        }
        return false;
    }
    let mut i: usize = 0;
    while i < e1.len() - a
        invariant
            a <= e1.len(), b <= e2.len(),
            a as nat == suffix_start(e1@.len(), start as nat),
            b as nat == suffix_start(e2@.len(), start as nat),
            e1.len() - a == e2.len() - b,
            i <= e1.len() - a,
            forall|j: int| 0 <= j < i ==> #[trigger] e1@[(a as int) + j] == e2@[(b as int) + j],
        decreases e1.len() - a - i,
    {
        if e1[a + i] != e2[b + i] {
            proof {
                reveal(Seq::skip);
                assert(e1@.skip(a as int)[i as int] != e2@.skip(b as int)[i as int]);
            }
            return false;
        }
        i += 1;
    }
    proof {
        reveal(Seq::skip);
        assert(e1@.skip(a as int).len() == e1.len() - a);
        assert(e2@.skip(b as int).len() == e2.len() - b);
        assert forall|j: int| 0 <= j < e1@.skip(a as int).len() implies
            #[trigger] e1@.skip(a as int)[j] == e2@.skip(b as int)[j] by {
            assert(e1@.skip(a as int)[j] == e1@[(a as int) + j]);
            assert(e2@.skip(b as int)[j] == e2@[(b as int) + j]);
        }
        assert(e1@.skip(a as int) =~= e2@.skip(b as int));
    }
    true
}
} // verus!
