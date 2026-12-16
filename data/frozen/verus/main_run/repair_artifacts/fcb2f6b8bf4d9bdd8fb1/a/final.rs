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

pub const BIN_HUGE: u64 = 73;

pub open spec fn valid_bin_idx(bin_idx: int) -> bool {
    1 <= bin_idx <= BIN_HUGE
}

pub open spec fn pow2(i: int) -> nat
    decreases i
{
    if i <= 0 {
        1
    } else {
        pow2(i - 1) * 2
    }
}

#[verifier::opaque]
pub open spec fn size_of_bin(bin_idx: int) -> nat
    recommends valid_bin_idx(bin_idx)
{
    if 1 <= bin_idx <= 8 {
       (usize::BITS / 8) as nat * (bin_idx as nat)
    } else if bin_idx == BIN_HUGE {
        // the "real" upper bound on this bucket is infinite
        // the lemmas on bin sizes assume each bin has a lower bound and upper bound
        // so we pretend this is the upper bound

        8 * (524288 + 1)
        //8 * (MEDIUM_OBJ_WSIZE_MAX as nat + 1)
    } else {
        let group = (bin_idx - 9) / 4;
        let inner = (bin_idx - 9) % 4;

        ((usize::BITS / 8) * (inner + 5) * pow2( (group + 1))) as nat
    }
}

pub open spec fn smallest_bin_fitting_size(size: int) -> int {
    let bytes_per_word = (usize::BITS / 8) as int;
    let wsize = (size + bytes_per_word - 1) / bytes_per_word;
    if wsize <= 1 {
        1
    } else if wsize <= 8 {
        wsize
    } else if wsize > 524288 {
        BIN_HUGE as int
    } else {
        let w = (wsize - 1) as u64;
        //let lz = w.leading_zeros();
        let lz = u64_leading_zeros(w);
        let b = (usize::BITS - 1 - lz) as u8;
        let shifted = (w >> (b - 2) as u64) as u8;
        let bin_idx = ((b * 4) + (shifted & 0x03)) - 3;
        bin_idx
    }
}

spec fn property_bounds_for_smallest_bitting_size(size:int) -> bool
{
    valid_bin_idx(smallest_bin_fitting_size(size)) &&
    size_of_bin(smallest_bin_fitting_size(size)) >= size
}

// Fast path for byte sizes covered by the first eight bins.
pub fn small_bin_for_size(size: u64) -> (bin: u64)
    requires size <= 64, usize::BITS == 64,
    ensures bin as int == smallest_bin_fitting_size(size as int),
{
    if size <= 8 { 1 } else { (size + 7) / 8 }
}

spec fn check_bounds_for_smallest_bitting_size(size_start:int, size_end:int) -> bool
    decreases size_end - size_start,
{
   if size_start >= size_end {
       true
   } else {
          property_bounds_for_smallest_bitting_size(size_start)
       && check_bounds_for_smallest_bitting_size(size_start + 1, size_end)
   }
}

proof fn bounds_at_size(size_start: int, size_end: int, size: int)
    requires
        size_start <= size < size_end,
        check_bounds_for_smallest_bitting_size(size_start, size_end),
    ensures
        property_bounds_for_smallest_bitting_size(size),
    decreases size - size_start,
{
    if size > size_start {
        bounds_at_size(size_start + 1, size_end, size);
    }
}

proof fn result_bounds_for_smallest_bitting_size(size_start:int, size_end:int)
    ensures
        check_bounds_for_smallest_bitting_size(size_start, size_end) ==>
            (forall |size| size_start <= size < size_end ==>
                 property_bounds_for_smallest_bitting_size(size)),
        forall |size: u64| size <= 64 && usize::BITS == 64 ==>
            smallest_bin_fitting_size(size as int) ==
                (if size <= 8 { 1int } else { (size as int + 7) / 8 }),
    decreases size_end - size_start,
{
    assert forall |size: u64| size <= 64 && usize::BITS == 64 implies
        smallest_bin_fitting_size(size as int) ==
            (if size <= 8 { 1int } else { (size as int + 7) / 8 }) by {
        let wsize = (size as int + 7) / 8;
        assert(wsize <= 8);
        if size <= 8 {
            assert(wsize <= 1);
        } else {
            assert(wsize > 1);
        }
    }
    if check_bounds_for_smallest_bitting_size(size_start, size_end) {
        assert forall |size: int| size_start <= size < size_end implies
            property_bounds_for_smallest_bitting_size(size) by {
            bounds_at_size(size_start, size_end, size);
        }
    }
}

}
