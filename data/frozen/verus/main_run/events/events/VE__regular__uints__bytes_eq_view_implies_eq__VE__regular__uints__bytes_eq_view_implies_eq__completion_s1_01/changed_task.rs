use vstd::prelude::*;

fn main() {}

verus!{

// File: src/regular/uints.rs
proof fn bytes_eq_view_implies_eq<const N: usize>(a: [u8; N], b: [u8; N]) -> (mismatch: int)
    ensures
        a@ =~= b@ <==> a == b,
        a == b ==> mismatch == -1,
        a != b ==> 0 <= mismatch < N && a@[mismatch] != b@[mismatch],
{
    0
}


}
