use vstd::prelude::*;

fn main() {}

verus!{

// File: src/regular/uints.rs
fn bytes_eq_view_implies_eq<const N: usize>(a: [u8; N], b: [u8; N]) -> (equal: bool)
    ensures
        equal <==> a == b,
        equal <==> a@ =~= b@,
{
    let mut i: usize = 0;
    while i < N
        invariant
            i <= N,
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases N - i,
    {
        if a[i] != b[i] {
            assert(a@ != b@);
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    assert(a =~= b);
    true
}

}
