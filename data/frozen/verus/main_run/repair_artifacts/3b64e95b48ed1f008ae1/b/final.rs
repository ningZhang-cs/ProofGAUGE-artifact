use vstd::prelude::*;


fn main() {}


verus! {

global size_of usize == 8;

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}

#[allow(unused_macros)]
macro_rules! is_bit_set {
    ($a:expr, $b:expr) => {
        $a & (1u64 << $b) == (1u64 << $b)
    }
}

#[verifier::external_body]
proof fn lemma_obtain_bit_index_1_aux(a: u64, hi: u64) -> (i: u64)
    requires
        a != 0,
        hi <= 64,
        a >> hi == 0,
    ensures
        i < hi,
        is_bit_set!(a, i),
{
    unimplemented!()
}

proof fn lemma_obtain_bit_index_1(a: usize) -> (b: usize)
    ensures b <= 64, (a == 0) <==> (b == 64),
        a != 0 ==> (b < 64 && is_bit_set(a, b))
{
    if a == 0 {
        return 64;
    }
    let x = a as u64;
    assert(x >> 64 == 0) by (bit_vector);
    let i = lemma_obtain_bit_index_1_aux(x, 64);
    let b = i as usize;
    reveal(is_bit_set);
    assert(a & (1usize << b) == (1usize << b)) by (bit_vector)
        requires
            i < 64,
            x == a as u64,
            b == i as usize,
            x & (1u64 << i) == (1u64 << i),
    ;
    b
}

}
