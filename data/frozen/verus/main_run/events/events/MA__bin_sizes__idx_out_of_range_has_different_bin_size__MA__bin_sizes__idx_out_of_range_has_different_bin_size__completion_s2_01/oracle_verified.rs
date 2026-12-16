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
    let wsize = (size + 7) / 8;
    assert(0 <= wsize <= 128);
    assert(!(pfd_lower(bin_idx) <= wsize <= pfd_upper(bin_idx)));
    assert(smallest_bin_fitting_size(size) == smallest_bin_fitting_size(wsize * INTPTR_SIZE));
    reveal(size_of_bin);
    reveal(u64_leading_zeros);
    if bin_idx == 1 {
        assert(check2_idx_out_of_range_has_different_bin_size(1, 2, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(1, 2, 0, 129);
    }
    if bin_idx == 2 {
        assert(check2_idx_out_of_range_has_different_bin_size(2, 3, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(2, 3, 0, 129);
    }
    if bin_idx == 3 {
        assert(check2_idx_out_of_range_has_different_bin_size(3, 4, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(3, 4, 0, 129);
    }
    if bin_idx == 4 {
        assert(check2_idx_out_of_range_has_different_bin_size(4, 5, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(4, 5, 0, 129);
    }
    if bin_idx == 5 {
        assert(check2_idx_out_of_range_has_different_bin_size(5, 6, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(5, 6, 0, 129);
    }
    if bin_idx == 6 {
        assert(check2_idx_out_of_range_has_different_bin_size(6, 7, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(6, 7, 0, 129);
    }
    if bin_idx == 7 {
        assert(check2_idx_out_of_range_has_different_bin_size(7, 8, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(7, 8, 0, 129);
    }
    if bin_idx == 8 {
        assert(check2_idx_out_of_range_has_different_bin_size(8, 9, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(8, 9, 0, 129);
    }
    if bin_idx == 9 {
        assert(check2_idx_out_of_range_has_different_bin_size(9, 10, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(9, 10, 0, 129);
    }
    if bin_idx == 10 {
        assert(check2_idx_out_of_range_has_different_bin_size(10, 11, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(10, 11, 0, 129);
    }
    if bin_idx == 11 {
        assert(check2_idx_out_of_range_has_different_bin_size(11, 12, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(11, 12, 0, 129);
    }
    if bin_idx == 12 {
        assert(check2_idx_out_of_range_has_different_bin_size(12, 13, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(12, 13, 0, 129);
    }
    if bin_idx == 13 {
        assert(check2_idx_out_of_range_has_different_bin_size(13, 14, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(13, 14, 0, 129);
    }
    if bin_idx == 14 {
        assert(check2_idx_out_of_range_has_different_bin_size(14, 15, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(14, 15, 0, 129);
    }
    if bin_idx == 15 {
        assert(check2_idx_out_of_range_has_different_bin_size(15, 16, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(15, 16, 0, 129);
    }
    if bin_idx == 16 {
        assert(check2_idx_out_of_range_has_different_bin_size(16, 17, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(16, 17, 0, 129);
    }
    if bin_idx == 17 {
        assert(check2_idx_out_of_range_has_different_bin_size(17, 18, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(17, 18, 0, 129);
    }
    if bin_idx == 18 {
        assert(check2_idx_out_of_range_has_different_bin_size(18, 19, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(18, 19, 0, 129);
    }
    if bin_idx == 19 {
        assert(check2_idx_out_of_range_has_different_bin_size(19, 20, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(19, 20, 0, 129);
    }
    if bin_idx == 20 {
        assert(check2_idx_out_of_range_has_different_bin_size(20, 21, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(20, 21, 0, 129);
    }
    if bin_idx == 21 {
        assert(check2_idx_out_of_range_has_different_bin_size(21, 22, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(21, 22, 0, 129);
    }
    if bin_idx == 22 {
        assert(check2_idx_out_of_range_has_different_bin_size(22, 23, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(22, 23, 0, 129);
    }
    if bin_idx == 23 {
        assert(check2_idx_out_of_range_has_different_bin_size(23, 24, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(23, 24, 0, 129);
    }
    if bin_idx == 24 {
        assert(check2_idx_out_of_range_has_different_bin_size(24, 25, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(24, 25, 0, 129);
    }
    if bin_idx == 25 {
        assert(check2_idx_out_of_range_has_different_bin_size(25, 26, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(25, 26, 0, 129);
    }
    if bin_idx == 26 {
        assert(check2_idx_out_of_range_has_different_bin_size(26, 27, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(26, 27, 0, 129);
    }
    if bin_idx == 27 {
        assert(check2_idx_out_of_range_has_different_bin_size(27, 28, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(27, 28, 0, 129);
    }
    if bin_idx == 28 {
        assert(check2_idx_out_of_range_has_different_bin_size(28, 29, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(28, 29, 0, 129);
    }
    if bin_idx == 29 {
        assert(check2_idx_out_of_range_has_different_bin_size(29, 30, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(29, 30, 0, 129);
    }
    if bin_idx == 30 {
        assert(check2_idx_out_of_range_has_different_bin_size(30, 31, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(30, 31, 0, 129);
    }
    if bin_idx == 31 {
        assert(check2_idx_out_of_range_has_different_bin_size(31, 32, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(31, 32, 0, 129);
    }
    if bin_idx == 32 {
        assert(check2_idx_out_of_range_has_different_bin_size(32, 33, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(32, 33, 0, 129);
    }
    if bin_idx == 33 {
        assert(check2_idx_out_of_range_has_different_bin_size(33, 34, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(33, 34, 0, 129);
    }
    if bin_idx == 34 {
        assert(check2_idx_out_of_range_has_different_bin_size(34, 35, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(34, 35, 0, 129);
    }
    if bin_idx == 35 {
        assert(check2_idx_out_of_range_has_different_bin_size(35, 36, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(35, 36, 0, 129);
    }
    if bin_idx == 36 {
        assert(check2_idx_out_of_range_has_different_bin_size(36, 37, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(36, 37, 0, 129);
    }
    if bin_idx == 37 {
        assert(check2_idx_out_of_range_has_different_bin_size(37, 38, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(37, 38, 0, 129);
    }
    if bin_idx == 38 {
        assert(check2_idx_out_of_range_has_different_bin_size(38, 39, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(38, 39, 0, 129);
    }
    if bin_idx == 39 {
        assert(check2_idx_out_of_range_has_different_bin_size(39, 40, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(39, 40, 0, 129);
    }
    if bin_idx == 40 {
        assert(check2_idx_out_of_range_has_different_bin_size(40, 41, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(40, 41, 0, 129);
    }
    if bin_idx == 41 {
        assert(check2_idx_out_of_range_has_different_bin_size(41, 42, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(41, 42, 0, 129);
    }
    if bin_idx == 42 {
        assert(check2_idx_out_of_range_has_different_bin_size(42, 43, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(42, 43, 0, 129);
    }
    if bin_idx == 43 {
        assert(check2_idx_out_of_range_has_different_bin_size(43, 44, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(43, 44, 0, 129);
    }
    if bin_idx == 44 {
        assert(check2_idx_out_of_range_has_different_bin_size(44, 45, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(44, 45, 0, 129);
    }
    if bin_idx == 45 {
        assert(check2_idx_out_of_range_has_different_bin_size(45, 46, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(45, 46, 0, 129);
    }
    if bin_idx == 46 {
        assert(check2_idx_out_of_range_has_different_bin_size(46, 47, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(46, 47, 0, 129);
    }
    if bin_idx == 47 {
        assert(check2_idx_out_of_range_has_different_bin_size(47, 48, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(47, 48, 0, 129);
    }
    if bin_idx == 48 {
        assert(check2_idx_out_of_range_has_different_bin_size(48, 49, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(48, 49, 0, 129);
    }
    if bin_idx == 49 {
        assert(check2_idx_out_of_range_has_different_bin_size(49, 50, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(49, 50, 0, 129);
    }
    if bin_idx == 50 {
        assert(check2_idx_out_of_range_has_different_bin_size(50, 51, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(50, 51, 0, 129);
    }
    if bin_idx == 51 {
        assert(check2_idx_out_of_range_has_different_bin_size(51, 52, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(51, 52, 0, 129);
    }
    if bin_idx == 52 {
        assert(check2_idx_out_of_range_has_different_bin_size(52, 53, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(52, 53, 0, 129);
    }
    if bin_idx == 53 {
        assert(check2_idx_out_of_range_has_different_bin_size(53, 54, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(53, 54, 0, 129);
    }
    if bin_idx == 54 {
        assert(check2_idx_out_of_range_has_different_bin_size(54, 55, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(54, 55, 0, 129);
    }
    if bin_idx == 55 {
        assert(check2_idx_out_of_range_has_different_bin_size(55, 56, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(55, 56, 0, 129);
    }
    if bin_idx == 56 {
        assert(check2_idx_out_of_range_has_different_bin_size(56, 57, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(56, 57, 0, 129);
    }
    if bin_idx == 57 {
        assert(check2_idx_out_of_range_has_different_bin_size(57, 58, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(57, 58, 0, 129);
    }
    if bin_idx == 58 {
        assert(check2_idx_out_of_range_has_different_bin_size(58, 59, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(58, 59, 0, 129);
    }
    if bin_idx == 59 {
        assert(check2_idx_out_of_range_has_different_bin_size(59, 60, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(59, 60, 0, 129);
    }
    if bin_idx == 60 {
        assert(check2_idx_out_of_range_has_different_bin_size(60, 61, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(60, 61, 0, 129);
    }
    if bin_idx == 61 {
        assert(check2_idx_out_of_range_has_different_bin_size(61, 62, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(61, 62, 0, 129);
    }
    if bin_idx == 62 {
        assert(check2_idx_out_of_range_has_different_bin_size(62, 63, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(62, 63, 0, 129);
    }
    if bin_idx == 63 {
        assert(check2_idx_out_of_range_has_different_bin_size(63, 64, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(63, 64, 0, 129);
    }
    if bin_idx == 64 {
        assert(check2_idx_out_of_range_has_different_bin_size(64, 65, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(64, 65, 0, 129);
    }
    if bin_idx == 65 {
        assert(check2_idx_out_of_range_has_different_bin_size(65, 66, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(65, 66, 0, 129);
    }
    if bin_idx == 66 {
        assert(check2_idx_out_of_range_has_different_bin_size(66, 67, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(66, 67, 0, 129);
    }
    if bin_idx == 67 {
        assert(check2_idx_out_of_range_has_different_bin_size(67, 68, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(67, 68, 0, 129);
    }
    if bin_idx == 68 {
        assert(check2_idx_out_of_range_has_different_bin_size(68, 69, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(68, 69, 0, 129);
    }
    if bin_idx == 69 {
        assert(check2_idx_out_of_range_has_different_bin_size(69, 70, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(69, 70, 0, 129);
    }
    if bin_idx == 70 {
        assert(check2_idx_out_of_range_has_different_bin_size(70, 71, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(70, 71, 0, 129);
    }
    if bin_idx == 71 {
        assert(check2_idx_out_of_range_has_different_bin_size(71, 72, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(71, 72, 0, 129);
    }
    if bin_idx == 72 {
        assert(check2_idx_out_of_range_has_different_bin_size(72, 73, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(72, 73, 0, 129);
    }
    if bin_idx == 73 {
        assert(check2_idx_out_of_range_has_different_bin_size(73, 74, 0, 129)) by (compute);
        result2_idx_out_of_range_has_different_bin_size(73, 74, 0, 129);
    }
    assert(property_idx_out_of_range_has_different_bin_size(bin_idx, wsize));
}

}
