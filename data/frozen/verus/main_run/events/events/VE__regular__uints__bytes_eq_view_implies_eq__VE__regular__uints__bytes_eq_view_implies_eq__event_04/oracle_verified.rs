use vstd::prelude::*;

fn main() {}

verus!{

// File: src/regular/uints.rs
struct ByteBlock<const N: usize> {
    bytes: [u8; N],
}

proof fn bytes_eq_view_implies_eq<const N: usize>(a: ByteBlock<N>, b: ByteBlock<N>)
    ensures
        a.bytes@ =~= b.bytes@ <==> a == b,
{
    if a.bytes@ =~= b.bytes@ {
        assert(a.bytes =~= b.bytes);
        assert(a =~= b);
    }
}

}
