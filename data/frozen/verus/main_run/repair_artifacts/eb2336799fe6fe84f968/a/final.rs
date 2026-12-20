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

pub const SEGMENT_BIN_MAX: usize = 31;

pub open spec fn valid_sbin_idx(sbin_idx: int) -> bool {
    0 <= sbin_idx <= SEGMENT_BIN_MAX
}

pub open spec fn smallest_sbin_fitting_size(i: int) -> int
{
    if i <= 8 {
        i
    } else {
        let w = (i - 1) as u64;
        //let lz = w.leading_zeros();
        let lz = u64_leading_zeros(w);
        let b = (usize::BITS - 1 - lz) as u8;
        let sbin_idx = ((b << 2u8) as u64 | ((w >> (b as u64 - 2) as u64) & 0x03)) - 4;
        sbin_idx
    }
}

spec fn property_sbin_idx_smallest_sbin_fitting_size(size:int) -> bool
{
    valid_sbin_idx(smallest_sbin_fitting_size(size))
}

spec fn check_sbin_idx_smallest_sbin_fitting_size(size_start:int, size_end:int) -> bool
    decreases size_end - size_start,
{
   if size_start >= size_end {
       true
   } else {
          property_sbin_idx_smallest_sbin_fitting_size(size_start)
       && check_sbin_idx_smallest_sbin_fitting_size(size_start + 1, size_end)
   }
}

proof fn check_implies_property(size_start: int, size_end: int, size: int)
    requires
        size_start <= size < size_end,
        check_sbin_idx_smallest_sbin_fitting_size(size_start, size_end),
    ensures
        property_sbin_idx_smallest_sbin_fitting_size(size),
    decreases size - size_start,
{
    if size_start < size {
        check_implies_property(size_start + 1, size_end, size);
    }
}

fn result_sbin_idx_smallest_sbin_fitting_size(size_start: i64, size_end: i64) -> (length: u64)
    ensures
        length as int == if size_start < size_end { size_end as int - size_start as int } else { 0 },
        check_sbin_idx_smallest_sbin_fitting_size(size_start as int, size_end as int) ==>
            (forall |size: int| size_start as int <= size < size_end as int ==>
                property_sbin_idx_smallest_sbin_fitting_size(size)),
{
    proof {
        if check_sbin_idx_smallest_sbin_fitting_size(size_start as int, size_end as int) {
            assert forall |size: int| size_start as int <= size < size_end as int implies
                property_sbin_idx_smallest_sbin_fitting_size(size) by {
                check_implies_property(size_start as int, size_end as int, size);
            }
        }
    }
    if size_start < size_end {
        (size_end as i128 - size_start as i128) as u64
    } else {
        0
    }
}

}
