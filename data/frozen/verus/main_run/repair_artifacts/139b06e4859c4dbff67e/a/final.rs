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

pub const INTPTR_SIZE: u64 = 8;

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

pub open spec fn pfd_lower(bin_idx: int) -> nat
    recommends valid_bin_idx(bin_idx)
{
    if bin_idx == 1 {
        0
    } else {
        size_of_bin(bin_idx - 1) / INTPTR_SIZE as nat + 1
    }
}

pub open spec fn pfd_upper(bin_idx: int) -> nat
    recommends valid_bin_idx(bin_idx)
{
    size_of_bin(bin_idx) / INTPTR_SIZE as nat
}

spec fn property_idx_out_of_range_has_different_bin_size(bin_idx: int, wsize:int) -> bool
{
    valid_bin_idx(bin_idx) &&
    !(pfd_lower(bin_idx) <= wsize <= pfd_upper(bin_idx)) && 
    0 <= wsize <= 128 
    ==> 
    smallest_bin_fitting_size(wsize * INTPTR_SIZE) != bin_idx
}

spec fn check_idx_out_of_range_has_different_bin_size(bin_idx: int, wsize_start: int, wsize_end: int) -> bool
    decreases if wsize_start < wsize_end { wsize_end - wsize_start } else { 0 },
{
    if wsize_start >= wsize_end {
        true
    } else {
        property_idx_out_of_range_has_different_bin_size(bin_idx, wsize_start)
        && (wsize_start + 1 >= wsize_end || property_idx_out_of_range_has_different_bin_size(bin_idx, wsize_start + 1))
        && check_idx_out_of_range_has_different_bin_size(bin_idx, wsize_start + 2, wsize_end)
    }
}

// Scan the per-size results in pairs, stopping as soon as a failure is found.
fn all_checked_sizes_pass(results: &Vec<bool>, Ghost(bin_idx): Ghost<int>, Ghost(wsize_start): Ghost<int>) -> (all_pass: bool)
    requires forall |i: int| 0 <= i < results.len() ==>
        results[i] == property_idx_out_of_range_has_different_bin_size(bin_idx, wsize_start + i),
    ensures
        all_pass == (forall |i: int| 0 <= i < results.len() ==> results[i]),
        all_pass ==> (forall |wsize: int| wsize_start <= wsize < wsize_start + results.len() ==>
            property_idx_out_of_range_has_different_bin_size(bin_idx, wsize)),
{
    let mut i: usize = 0;
    while i < results.len()
        invariant
            i <= results.len(),
            forall |j: int| 0 <= j < i ==> results[j],
        decreases results.len() - i,
    {
        if !results[i] { return false; }
        i = i + 1;
        if i < results.len() {
            if !results[i] { return false; }
            i = i + 1;
        }
    }
    proof {
        assert forall |wsize: int| wsize_start <= wsize < wsize_start + results.len()
            implies property_idx_out_of_range_has_different_bin_size(bin_idx, wsize) by {
            let j = wsize - wsize_start;
            assert(results[j]);
            assert(results[j] == property_idx_out_of_range_has_different_bin_size(bin_idx, wsize_start + j));
        }
    }
    true
}

proof fn result_idx_out_of_range_has_different_bin_size(bin_idx: int, wsize_start:int, wsize_end:int)
    ensures
        check_idx_out_of_range_has_different_bin_size(bin_idx, wsize_start, wsize_end) ==>
            (forall |wsize| wsize_start <= wsize < wsize_end ==>
                 property_idx_out_of_range_has_different_bin_size(bin_idx, wsize)),
    decreases if wsize_start < wsize_end { wsize_end - wsize_start } else { 0 },
{
    if check_idx_out_of_range_has_different_bin_size(bin_idx, wsize_start, wsize_end) {
        assert forall |wsize: int| wsize_start <= wsize < wsize_end implies
            property_idx_out_of_range_has_different_bin_size(bin_idx, wsize) by {
            lemma_check_contains(bin_idx, wsize_start, wsize_end, wsize);
        }
    }
}

proof fn lemma_check_contains(bin_idx: int, start: int, end: int, wsize: int)
    requires
        start <= wsize < end,
        check_idx_out_of_range_has_different_bin_size(bin_idx, start, end),
    ensures
        property_idx_out_of_range_has_different_bin_size(bin_idx, wsize),
    decreases wsize - start,
{
    if wsize >= start + 2 {
        lemma_check_contains(bin_idx, start + 2, end, wsize);
    }
}

}
