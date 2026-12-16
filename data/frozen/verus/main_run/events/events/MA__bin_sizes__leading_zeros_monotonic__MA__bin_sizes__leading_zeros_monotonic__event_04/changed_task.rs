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

proof fn leading_zeros_monotonic(w: u64)
    ensures
        forall |x: u64| x < w ==> binary_size(x) <= binary_size(w),
{
}

}
