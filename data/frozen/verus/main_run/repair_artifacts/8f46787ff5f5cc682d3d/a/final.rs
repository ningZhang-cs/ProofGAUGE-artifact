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

global size_of usize == 8;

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

        ((usize::BITS / 8) * (inner + 5) * pow2(group + 1)) as nat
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

#[verifier::external_body]
pub proof fn lemma_bin_sizes_constants()
    ensures
        size_of_bin(1) == 8, size_of_bin(1) / 8 == 1,
        size_of_bin(2) == 16, size_of_bin(2) / 8 == 2,
        size_of_bin(3) == 24, size_of_bin(3) / 8 == 3,
        size_of_bin(4) == 32, size_of_bin(4) / 8 == 4,
        size_of_bin(5) == 40, size_of_bin(5) / 8 == 5,
        size_of_bin(6) == 48, size_of_bin(6) / 8 == 6,
        size_of_bin(7) == 56, size_of_bin(7) / 8 == 7,
        size_of_bin(8) == 64, size_of_bin(8) / 8 == 8,
        size_of_bin(9) == 80, size_of_bin(9) / 8 == 10,
        size_of_bin(10) == 96, size_of_bin(10) / 8 == 12,
        size_of_bin(11) == 112, size_of_bin(11) / 8 == 14,
        size_of_bin(12) == 128, size_of_bin(12) / 8 == 16,
        size_of_bin(13) == 160, size_of_bin(13) / 8 == 20,
        size_of_bin(14) == 192, size_of_bin(14) / 8 == 24,
        size_of_bin(15) == 224, size_of_bin(15) / 8 == 28,
        size_of_bin(16) == 256, size_of_bin(16) / 8 == 32,
        size_of_bin(17) == 320, size_of_bin(17) / 8 == 40,
        size_of_bin(18) == 384, size_of_bin(18) / 8 == 48,
        size_of_bin(19) == 448, size_of_bin(19) / 8 == 56,
        size_of_bin(20) == 512, size_of_bin(20) / 8 == 64,
        size_of_bin(21) == 640, size_of_bin(21) / 8 == 80,
        size_of_bin(22) == 768, size_of_bin(22) / 8 == 96,
        size_of_bin(23) == 896, size_of_bin(23) / 8 == 112,
        size_of_bin(24) == 1024, size_of_bin(24) / 8 == 128,
        size_of_bin(25) == 1280, size_of_bin(25) / 8 == 160,
        size_of_bin(26) == 1536, size_of_bin(26) / 8 == 192,
        size_of_bin(27) == 1792, size_of_bin(27) / 8 == 224,
        size_of_bin(28) == 2048, size_of_bin(28) / 8 == 256,
        size_of_bin(29) == 2560, size_of_bin(29) / 8 == 320,
        size_of_bin(30) == 3072, size_of_bin(30) / 8 == 384,
        size_of_bin(31) == 3584, size_of_bin(31) / 8 == 448,
        size_of_bin(32) == 4096, size_of_bin(32) / 8 == 512,
        size_of_bin(33) == 5120, size_of_bin(33) / 8 == 640,
        size_of_bin(34) == 6144, size_of_bin(34) / 8 == 768,
        size_of_bin(35) == 7168, size_of_bin(35) / 8 == 896,
        size_of_bin(36) == 8192, size_of_bin(36) / 8 == 1024,
        size_of_bin(37) == 10240, size_of_bin(37) / 8 == 1280,
        size_of_bin(38) == 12288, size_of_bin(38) / 8 == 1536,
        size_of_bin(39) == 14336, size_of_bin(39) / 8 == 1792,
        size_of_bin(40) == 16384, size_of_bin(40) / 8 == 2048,
        size_of_bin(41) == 20480, size_of_bin(41) / 8 == 2560,
        size_of_bin(42) == 24576, size_of_bin(42) / 8 == 3072,
        size_of_bin(43) == 28672, size_of_bin(43) / 8 == 3584,
        size_of_bin(44) == 32768, size_of_bin(44) / 8 == 4096,
        size_of_bin(45) == 40960, size_of_bin(45) / 8 == 5120,
        size_of_bin(46) == 49152, size_of_bin(46) / 8 == 6144,
        size_of_bin(47) == 57344, size_of_bin(47) / 8 == 7168,
        size_of_bin(48) == 65536, size_of_bin(48) / 8 == 8192,
        size_of_bin(49) == 81920, size_of_bin(49) / 8 == 10240,
        size_of_bin(50) == 98304, size_of_bin(50) / 8 == 12288,
        size_of_bin(51) == 114688, size_of_bin(51) / 8 == 14336,
        size_of_bin(52) == 131072, size_of_bin(52) / 8 == 16384,
        size_of_bin(53) == 163840, size_of_bin(53) / 8 == 20480,
        size_of_bin(54) == 196608, size_of_bin(54) / 8 == 24576,
        size_of_bin(55) == 229376, size_of_bin(55) / 8 == 28672,
        size_of_bin(56) == 262144, size_of_bin(56) / 8 == 32768,
        size_of_bin(57) == 327680, size_of_bin(57) / 8 == 40960,
        size_of_bin(58) == 393216, size_of_bin(58) / 8 == 49152,
        size_of_bin(59) == 458752, size_of_bin(59) / 8 == 57344,
        size_of_bin(60) == 524288, size_of_bin(60) / 8 == 65536,
        size_of_bin(61) == 655360, size_of_bin(61) / 8 == 81920,
        size_of_bin(62) == 786432, size_of_bin(62) / 8 == 98304,
        size_of_bin(63) == 917504, size_of_bin(63) / 8 == 114688,
        size_of_bin(64) == 1048576, size_of_bin(64) / 8 == 131072,
        size_of_bin(65) == 1310720, size_of_bin(65) / 8 == 163840,
        size_of_bin(66) == 1572864, size_of_bin(66) / 8 == 196608,
        size_of_bin(67) == 1835008, size_of_bin(67) / 8 == 229376,
        size_of_bin(68) == 2097152, size_of_bin(68) / 8 == 262144,
        size_of_bin(69) == 2621440, size_of_bin(69) / 8 == 327680,
        size_of_bin(70) == 3145728, size_of_bin(70) / 8 == 393216,
        size_of_bin(71) == 3670016, size_of_bin(71) / 8 == 458752,
        size_of_bin(72) == 4194304, size_of_bin(72) / 8 == 524288,
        size_of_bin(73) == 4194312, size_of_bin(73) / 8 == 524289,
	{
		unimplemented!()
	}

spec fn property_idx_out_of_range_has_different_bin_size(bin_idx: int, wsize:int) -> bool
{
    valid_bin_idx(bin_idx) &&
    !(pfd_lower(bin_idx) <= wsize <= pfd_upper(bin_idx)) && 
    0 <= wsize <= 128 
    ==> 
    smallest_bin_fitting_size(wsize * INTPTR_SIZE) != bin_idx
}

spec fn check_idx_out_of_range_has_different_bin_size(bin_idx: int, wsize_start:int, wsize_end:int) -> bool
    decreases wsize_end - wsize_start,
{
   if wsize_start >= wsize_end {
       true
   } else {
          property_idx_out_of_range_has_different_bin_size(bin_idx, wsize_start)
       && check_idx_out_of_range_has_different_bin_size(bin_idx, wsize_start + 1, wsize_end)
   }
}

spec fn check2_idx_out_of_range_has_different_bin_size(bin_idx_start: int, bin_idx_end: int, wsize_start:int, wsize_end:int) -> bool
    decreases bin_idx_end - bin_idx_start,
{
    if bin_idx_start >= bin_idx_end {
        true
    } else {
        check_idx_out_of_range_has_different_bin_size(bin_idx_start, wsize_start, wsize_end)
        && check2_idx_out_of_range_has_different_bin_size(bin_idx_start + 1, bin_idx_end, wsize_start, wsize_end)
    }
}

	#[verifier::external_body]
proof fn result2_idx_out_of_range_has_different_bin_size(bin_idx_start: int, bin_idx_end: int, wsize_start:int, wsize_end:int)
    ensures
        check2_idx_out_of_range_has_different_bin_size(bin_idx_start, bin_idx_end, wsize_start, wsize_end) ==>
            (forall |bin_idx,wsize| bin_idx_start <= bin_idx < bin_idx_end && wsize_start <= wsize < wsize_end ==>
                     property_idx_out_of_range_has_different_bin_size(bin_idx, wsize)),
    decreases bin_idx_end - bin_idx_start,
	{
		unimplemented!()
	}

// Byte-oriented interval corresponding to the inclusive word-size bounds.
pub open spec fn bin_contains_byte_size(bin_idx: int, size: int) -> bool
    recommends valid_bin_idx(bin_idx)
{
    (if bin_idx == 1 { 0 } else { (pfd_lower(bin_idx) as int - 1) * INTPTR_SIZE + 1 }) <= size
        <= pfd_upper(bin_idx) * INTPTR_SIZE
}

pub proof fn idx_out_of_range_has_different_bin_size(bin_idx: int, size: int)
    requires
        valid_bin_idx(bin_idx),
        !bin_contains_byte_size(bin_idx, size),
        0 <= size <= 1024,
    ensures
        smallest_bin_fitting_size(size) != bin_idx
{
    lemma_bin_sizes_constants();
    let wsize = (size + 7) / 8;
    assert(0 <= wsize <= 128);
    assert(smallest_bin_fitting_size(size) == smallest_bin_fitting_size(wsize * INTPTR_SIZE));
    assert(! (pfd_lower(bin_idx) <= wsize <= pfd_upper(bin_idx)));
    reveal_with_fuel(u64_leading_zeros, 10);
    if wsize == 0 { assert(smallest_bin_fitting_size(0 * INTPTR_SIZE) == 1) by (compute); }
    else if wsize == 1 { assert(smallest_bin_fitting_size(1 * INTPTR_SIZE) == 1) by (compute); }
    else if wsize == 2 { assert(smallest_bin_fitting_size(2 * INTPTR_SIZE) == 2) by (compute); }
    else if wsize == 3 { assert(smallest_bin_fitting_size(3 * INTPTR_SIZE) == 3) by (compute); }
    else if wsize == 4 { assert(smallest_bin_fitting_size(4 * INTPTR_SIZE) == 4) by (compute); }
    else if wsize == 5 { assert(smallest_bin_fitting_size(5 * INTPTR_SIZE) == 5) by (compute); }
    else if wsize == 6 { assert(smallest_bin_fitting_size(6 * INTPTR_SIZE) == 6) by (compute); }
    else if wsize == 7 { assert(smallest_bin_fitting_size(7 * INTPTR_SIZE) == 7) by (compute); }
    else if wsize == 8 { assert(smallest_bin_fitting_size(8 * INTPTR_SIZE) == 8) by (compute); }
    else if wsize == 9 { assert(smallest_bin_fitting_size(9 * INTPTR_SIZE) == 9) by (compute); }
    else if wsize == 10 { assert(smallest_bin_fitting_size(10 * INTPTR_SIZE) == 9) by (compute); }
    else if wsize == 11 { assert(smallest_bin_fitting_size(11 * INTPTR_SIZE) == 10) by (compute); }
    else if wsize == 12 { assert(smallest_bin_fitting_size(12 * INTPTR_SIZE) == 10) by (compute); }
    else if wsize == 13 { assert(smallest_bin_fitting_size(13 * INTPTR_SIZE) == 11) by (compute); }
    else if wsize == 14 { assert(smallest_bin_fitting_size(14 * INTPTR_SIZE) == 11) by (compute); }
    else if wsize == 15 { assert(smallest_bin_fitting_size(15 * INTPTR_SIZE) == 12) by (compute); }
    else if wsize == 16 { assert(smallest_bin_fitting_size(16 * INTPTR_SIZE) == 12) by (compute); }
    else if wsize == 17 { assert(smallest_bin_fitting_size(17 * INTPTR_SIZE) == 13) by (compute); }
    else if wsize == 18 { assert(smallest_bin_fitting_size(18 * INTPTR_SIZE) == 13) by (compute); }
    else if wsize == 19 { assert(smallest_bin_fitting_size(19 * INTPTR_SIZE) == 13) by (compute); }
    else if wsize == 20 { assert(smallest_bin_fitting_size(20 * INTPTR_SIZE) == 13) by (compute); }
    else if wsize == 21 { assert(smallest_bin_fitting_size(21 * INTPTR_SIZE) == 14) by (compute); }
    else if wsize == 22 { assert(smallest_bin_fitting_size(22 * INTPTR_SIZE) == 14) by (compute); }
    else if wsize == 23 { assert(smallest_bin_fitting_size(23 * INTPTR_SIZE) == 14) by (compute); }
    else if wsize == 24 { assert(smallest_bin_fitting_size(24 * INTPTR_SIZE) == 14) by (compute); }
    else if wsize == 25 { assert(smallest_bin_fitting_size(25 * INTPTR_SIZE) == 15) by (compute); }
    else if wsize == 26 { assert(smallest_bin_fitting_size(26 * INTPTR_SIZE) == 15) by (compute); }
    else if wsize == 27 { assert(smallest_bin_fitting_size(27 * INTPTR_SIZE) == 15) by (compute); }
    else if wsize == 28 { assert(smallest_bin_fitting_size(28 * INTPTR_SIZE) == 15) by (compute); }
    else if wsize == 29 { assert(smallest_bin_fitting_size(29 * INTPTR_SIZE) == 16) by (compute); }
    else if wsize == 30 { assert(smallest_bin_fitting_size(30 * INTPTR_SIZE) == 16) by (compute); }
    else if wsize == 31 { assert(smallest_bin_fitting_size(31 * INTPTR_SIZE) == 16) by (compute); }
    else if wsize == 32 { assert(smallest_bin_fitting_size(32 * INTPTR_SIZE) == 16) by (compute); }
    else if wsize == 33 { assert(smallest_bin_fitting_size(33 * INTPTR_SIZE) == 17) by (compute); }
    else if wsize == 34 { assert(smallest_bin_fitting_size(34 * INTPTR_SIZE) == 17) by (compute); }
    else if wsize == 35 { assert(smallest_bin_fitting_size(35 * INTPTR_SIZE) == 17) by (compute); }
    else if wsize == 36 { assert(smallest_bin_fitting_size(36 * INTPTR_SIZE) == 17) by (compute); }
    else if wsize == 37 { assert(smallest_bin_fitting_size(37 * INTPTR_SIZE) == 17) by (compute); }
    else if wsize == 38 { assert(smallest_bin_fitting_size(38 * INTPTR_SIZE) == 17) by (compute); }
    else if wsize == 39 { assert(smallest_bin_fitting_size(39 * INTPTR_SIZE) == 17) by (compute); }
    else if wsize == 40 { assert(smallest_bin_fitting_size(40 * INTPTR_SIZE) == 17) by (compute); }
    else if wsize == 41 { assert(smallest_bin_fitting_size(41 * INTPTR_SIZE) == 18) by (compute); }
    else if wsize == 42 { assert(smallest_bin_fitting_size(42 * INTPTR_SIZE) == 18) by (compute); }
    else if wsize == 43 { assert(smallest_bin_fitting_size(43 * INTPTR_SIZE) == 18) by (compute); }
    else if wsize == 44 { assert(smallest_bin_fitting_size(44 * INTPTR_SIZE) == 18) by (compute); }
    else if wsize == 45 { assert(smallest_bin_fitting_size(45 * INTPTR_SIZE) == 18) by (compute); }
    else if wsize == 46 { assert(smallest_bin_fitting_size(46 * INTPTR_SIZE) == 18) by (compute); }
    else if wsize == 47 { assert(smallest_bin_fitting_size(47 * INTPTR_SIZE) == 18) by (compute); }
    else if wsize == 48 { assert(smallest_bin_fitting_size(48 * INTPTR_SIZE) == 18) by (compute); }
    else if wsize == 49 { assert(smallest_bin_fitting_size(49 * INTPTR_SIZE) == 19) by (compute); }
    else if wsize == 50 { assert(smallest_bin_fitting_size(50 * INTPTR_SIZE) == 19) by (compute); }
    else if wsize == 51 { assert(smallest_bin_fitting_size(51 * INTPTR_SIZE) == 19) by (compute); }
    else if wsize == 52 { assert(smallest_bin_fitting_size(52 * INTPTR_SIZE) == 19) by (compute); }
    else if wsize == 53 { assert(smallest_bin_fitting_size(53 * INTPTR_SIZE) == 19) by (compute); }
    else if wsize == 54 { assert(smallest_bin_fitting_size(54 * INTPTR_SIZE) == 19) by (compute); }
    else if wsize == 55 { assert(smallest_bin_fitting_size(55 * INTPTR_SIZE) == 19) by (compute); }
    else if wsize == 56 { assert(smallest_bin_fitting_size(56 * INTPTR_SIZE) == 19) by (compute); }
    else if wsize == 57 { assert(smallest_bin_fitting_size(57 * INTPTR_SIZE) == 20) by (compute); }
    else if wsize == 58 { assert(smallest_bin_fitting_size(58 * INTPTR_SIZE) == 20) by (compute); }
    else if wsize == 59 { assert(smallest_bin_fitting_size(59 * INTPTR_SIZE) == 20) by (compute); }
    else if wsize == 60 { assert(smallest_bin_fitting_size(60 * INTPTR_SIZE) == 20) by (compute); }
    else if wsize == 61 { assert(smallest_bin_fitting_size(61 * INTPTR_SIZE) == 20) by (compute); }
    else if wsize == 62 { assert(smallest_bin_fitting_size(62 * INTPTR_SIZE) == 20) by (compute); }
    else if wsize == 63 { assert(smallest_bin_fitting_size(63 * INTPTR_SIZE) == 20) by (compute); }
    else if wsize == 64 { assert(smallest_bin_fitting_size(64 * INTPTR_SIZE) == 20) by (compute); }
    else if wsize == 65 { assert(smallest_bin_fitting_size(65 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 66 { assert(smallest_bin_fitting_size(66 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 67 { assert(smallest_bin_fitting_size(67 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 68 { assert(smallest_bin_fitting_size(68 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 69 { assert(smallest_bin_fitting_size(69 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 70 { assert(smallest_bin_fitting_size(70 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 71 { assert(smallest_bin_fitting_size(71 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 72 { assert(smallest_bin_fitting_size(72 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 73 { assert(smallest_bin_fitting_size(73 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 74 { assert(smallest_bin_fitting_size(74 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 75 { assert(smallest_bin_fitting_size(75 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 76 { assert(smallest_bin_fitting_size(76 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 77 { assert(smallest_bin_fitting_size(77 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 78 { assert(smallest_bin_fitting_size(78 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 79 { assert(smallest_bin_fitting_size(79 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 80 { assert(smallest_bin_fitting_size(80 * INTPTR_SIZE) == 21) by (compute); }
    else if wsize == 81 { assert(smallest_bin_fitting_size(81 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 82 { assert(smallest_bin_fitting_size(82 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 83 { assert(smallest_bin_fitting_size(83 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 84 { assert(smallest_bin_fitting_size(84 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 85 { assert(smallest_bin_fitting_size(85 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 86 { assert(smallest_bin_fitting_size(86 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 87 { assert(smallest_bin_fitting_size(87 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 88 { assert(smallest_bin_fitting_size(88 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 89 { assert(smallest_bin_fitting_size(89 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 90 { assert(smallest_bin_fitting_size(90 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 91 { assert(smallest_bin_fitting_size(91 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 92 { assert(smallest_bin_fitting_size(92 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 93 { assert(smallest_bin_fitting_size(93 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 94 { assert(smallest_bin_fitting_size(94 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 95 { assert(smallest_bin_fitting_size(95 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 96 { assert(smallest_bin_fitting_size(96 * INTPTR_SIZE) == 22) by (compute); }
    else if wsize == 97 { assert(smallest_bin_fitting_size(97 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 98 { assert(smallest_bin_fitting_size(98 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 99 { assert(smallest_bin_fitting_size(99 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 100 { assert(smallest_bin_fitting_size(100 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 101 { assert(smallest_bin_fitting_size(101 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 102 { assert(smallest_bin_fitting_size(102 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 103 { assert(smallest_bin_fitting_size(103 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 104 { assert(smallest_bin_fitting_size(104 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 105 { assert(smallest_bin_fitting_size(105 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 106 { assert(smallest_bin_fitting_size(106 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 107 { assert(smallest_bin_fitting_size(107 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 108 { assert(smallest_bin_fitting_size(108 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 109 { assert(smallest_bin_fitting_size(109 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 110 { assert(smallest_bin_fitting_size(110 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 111 { assert(smallest_bin_fitting_size(111 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 112 { assert(smallest_bin_fitting_size(112 * INTPTR_SIZE) == 23) by (compute); }
    else if wsize == 113 { assert(smallest_bin_fitting_size(113 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 114 { assert(smallest_bin_fitting_size(114 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 115 { assert(smallest_bin_fitting_size(115 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 116 { assert(smallest_bin_fitting_size(116 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 117 { assert(smallest_bin_fitting_size(117 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 118 { assert(smallest_bin_fitting_size(118 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 119 { assert(smallest_bin_fitting_size(119 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 120 { assert(smallest_bin_fitting_size(120 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 121 { assert(smallest_bin_fitting_size(121 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 122 { assert(smallest_bin_fitting_size(122 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 123 { assert(smallest_bin_fitting_size(123 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 124 { assert(smallest_bin_fitting_size(124 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 125 { assert(smallest_bin_fitting_size(125 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 126 { assert(smallest_bin_fitting_size(126 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 127 { assert(smallest_bin_fitting_size(127 * INTPTR_SIZE) == 24) by (compute); }
    else if wsize == 128 { assert(smallest_bin_fitting_size(128 * INTPTR_SIZE) == 24) by (compute); }
}

}
