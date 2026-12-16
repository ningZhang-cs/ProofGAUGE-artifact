use vstd::prelude::*;

fn main() {}

verus!{

// File: src/regular/uints.rs
proof fn bytes_eq_view_implies_eq<const N: usize, const M: usize>(a: [u8; N], b: [u8; M], c: [u8; N])
    ensures
        a@ =~= b@ <==> (N == M && forall|i: int| 0 <= i < N ==> a@[i] == b@[i]),
        a@ =~= b@ ==> (b@ =~= c@ <==> a == c),
{
    assert(a@.len() == N);
    assert(b@.len() == M);
    if N == M && forall|i: int| 0 <= i < N ==> a@[i] == b@[i] {
        assert(a@ =~= b@);
    }
    if a@ =~= b@ && b@ =~= c@ {
        assert(a@ =~= c@);
        assert(a =~= c);
        assert(a == c);
    }
    if a@ =~= b@ && a == c {
        assert(b@ =~= c@);
    }
}

}
