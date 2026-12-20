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

pub open spec fn bin_width_spec(w: u64) -> int {
    64 - u64_leading_zeros(w)
}

fn bin_width(w: u64) -> (width: u32)
    ensures width as int == bin_width_spec(w),
{
    64 - w.leading_zeros()
}

proof fn leading_zeros_monotonic(w: u64)
    ensures
        forall |x: u64| x < w ==> u64_leading_zeros(w) <= u64_leading_zeros(x),
        forall |x: u64| x < w ==> 0 <= #[trigger] bin_width_spec(x) <= bin_width_spec(w),
{
}

}
