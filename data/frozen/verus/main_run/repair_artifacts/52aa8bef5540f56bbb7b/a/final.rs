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

proof fn leading_zeros_bound(w: u64)
    ensures u64_leading_zeros(w) <= 64
    decreases w
{
    reveal(u64_leading_zeros);
    if w != 0 {
        leading_zeros_bound(w / 2);
    }
}

proof fn leading_zeros_pair(w: u64, x: u64)
    requires x <= w
    ensures u64_leading_zeros(w) <= u64_leading_zeros(x)
    decreases w
{
    reveal(u64_leading_zeros);
    if x == 0 {
        leading_zeros_bound(w);
    } else {
        assert(w != 0);
        assert(x / 2 <= w / 2);
        leading_zeros_pair(w / 2, x / 2);
    }
}

proof fn leading_zeros_monotonic(w:u64)
    ensures
       forall |x:u64| x < w ==> u64_leading_zeros(w) <= u64_leading_zeros(x),
       forall |x: u64| w > 0 && x <= w / 2 ==> u64_leading_zeros(w) < u64_leading_zeros(x),
{
    assert forall |x: u64| x < w implies u64_leading_zeros(w) <= u64_leading_zeros(x) by {
        leading_zeros_pair(w, x);
    }
    assert forall |x: u64| w > 0 && x <= w / 2 implies u64_leading_zeros(w) < u64_leading_zeros(x) by {
        leading_zeros_pair(w / 2, x);
        reveal(u64_leading_zeros);
    }
}

}
