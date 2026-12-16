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

spec fn property_sbin_bounds(size:int) -> bool
{
    let lz = u64_leading_zeros(size as u64);
    let b = (63 - lz) as u8;
    // Satisfy various type requirements
    (b  >= 2) &&
    (((b << 2u8) as u64 | ((size as u64 >> (b as u64 - 2) as u64) & 0x03)) >= 4) 
}

spec fn check_sbin_bounds(size_start:int, size_end:int) -> bool
    decreases size_end - size_start,
{
   if size_start >= size_end {
       true
   } else {
          property_sbin_bounds(size_start)
       && check_sbin_bounds(size_start + 1, size_end)
   }
}

proof fn sbin_bound_at(size_start: int, size_end: int, size: int)
    requires
        size_start <= size < size_end,
        check_sbin_bounds(size_start, size_end),
    ensures
        property_sbin_bounds(size),
    decreases size - size_start,
{
    reveal(check_sbin_bounds);
    if size_start < size {
        sbin_bound_at(size_start + 1, size_end, size);
    }
}

proof fn sbin_subrange(size_start: int, size_end: int, lo: int, hi: int)
    requires
        size_start <= lo <= hi <= size_end,
        check_sbin_bounds(size_start, size_end),
    ensures
        check_sbin_bounds(lo, hi),
    decreases hi - lo,
{
    reveal(check_sbin_bounds);
    if lo < hi {
        sbin_bound_at(size_start, size_end, lo);
        sbin_subrange(size_start, size_end, lo + 1, hi);
    }
}

proof fn result_sbin_bounds(size_start:int, size_end:int)
    ensures
        check_sbin_bounds(size_start, size_end) ==>
            (forall |size| size_start <= size < size_end ==>
                 property_sbin_bounds(size)),
        check_sbin_bounds(size_start, size_end) ==>
            (forall |lo:int, hi:int| size_start <= lo <= hi <= size_end ==>
                 check_sbin_bounds(lo, hi)),
{
    if check_sbin_bounds(size_start, size_end) {
        assert forall |size: int| size_start <= size < size_end implies
            property_sbin_bounds(size) by {
            sbin_bound_at(size_start, size_end, size);
        }
        assert forall |lo: int, hi: int| size_start <= lo <= hi <= size_end implies
            check_sbin_bounds(lo, hi) by {
            sbin_subrange(size_start, size_end, lo, hi);
        }
    }
}

}
