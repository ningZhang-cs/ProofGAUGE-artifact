use vstd::prelude::*;

use vstd::std_specs::bits::u64_leading_zeros;
fn main() {}

verus! {

/*
Definitions from vstd
-----
vstd::std_specs::bits
-----
#[verifier::opaque]
pub open spec fn u64_leading_zeros(i: u64) -> int
    decreases i,
{
    if i == 0 {
        64
    } else {
        u64_leading_zeros(i / 2) - 1
    }
}
-----
*/

pub open spec fn binary_size(w: u64) -> int {
    if w == 0 { 0 } else { 64 - u64_leading_zeros(w) }
}

proof fn leading_zeros_pair(w: u64, x: u64)
    requires x <= w,
    ensures u64_leading_zeros(w) <= u64_leading_zeros(x),
    decreases w,
{
    reveal(u64_leading_zeros);
    if w != 0 && x != 0 {
        assert(x / 2 <= w / 2) by (nonlinear_arith) requires x <= w;
        assert(w / 2 < w) by (nonlinear_arith) requires w > 0;
        leading_zeros_pair(w / 2, x / 2);
    }
}

proof fn leading_zeros_monotonic(w: u64)
    ensures
        forall |x: u64| x < w ==> binary_size(x) <= binary_size(w),
{
    reveal(u64_leading_zeros);
    assert forall |x: u64| x < w implies binary_size(x) <= binary_size(w) by {
        leading_zeros_pair(w, x);
    }
}

}
