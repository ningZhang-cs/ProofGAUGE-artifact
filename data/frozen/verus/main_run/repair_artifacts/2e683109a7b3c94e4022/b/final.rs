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

// Allocation requests now include one word of allocator metadata.
pub open spec fn smallest_bin_fitting_payload(payload: int) -> int {
    smallest_bin_fitting_size(payload + 8)
}

pub fn allocation_size_with_header(payload: u64) -> (total: u64)
    requires payload <= u64::MAX - 8,
    ensures total == payload + 8,
        smallest_bin_fitting_size(total as int) == smallest_bin_fitting_payload(payload as int),
{
    payload + 8
}

spec fn property_smallest_bin_fitting_size_size_of_bin(bin_idx:int) -> bool
{
    smallest_bin_fitting_size(size_of_bin(bin_idx) as int) == bin_idx
}

spec fn check_smallest_bin_fitting_size_size_of_bin(bin_idx_start:int, bin_idx_end:int) -> bool
    decreases bin_idx_end - bin_idx_start,
{
   if bin_idx_start >= bin_idx_end {
       true
   } else {
          property_smallest_bin_fitting_size_size_of_bin(bin_idx_start)
       && check_smallest_bin_fitting_size_size_of_bin(bin_idx_start + 1, bin_idx_end)
   }
}

#[verifier::external_body]
proof fn result_smallest_bin_fitting_size_size_of_bin(bin_idx_start:int, bin_idx_end:int)
    ensures
        check_smallest_bin_fitting_size_size_of_bin(bin_idx_start, bin_idx_end) ==>
            (forall |bin_idx| bin_idx_start <= bin_idx < bin_idx_end ==>
                 property_smallest_bin_fitting_size_size_of_bin(bin_idx)),
    decreases bin_idx_end - bin_idx_start,
	{
		unimplemented!()
	}

pub proof fn smallest_bin_fitting_size_size_of_bin(bin_idx: int)
    requires valid_bin_idx(bin_idx),
    ensures
        smallest_bin_fitting_size(size_of_bin(bin_idx) as int) == bin_idx,
        bin_idx >= 2 ==> smallest_bin_fitting_payload(size_of_bin(bin_idx) as int - 9) == bin_idx,
{
    lemma_bin_sizes_constants();
    reveal_with_fuel(u64_leading_zeros, 24);
    if bin_idx == 1 {
        assert(smallest_bin_fitting_size(8) == 1) by (compute);
    }
    else if bin_idx == 2 {
        assert(smallest_bin_fitting_size(16) == 2) by (compute);
    }
    else if bin_idx == 3 {
        assert(smallest_bin_fitting_size(24) == 3) by (compute);
    }
    else if bin_idx == 4 {
        assert(smallest_bin_fitting_size(32) == 4) by (compute);
    }
    else if bin_idx == 5 {
        assert(smallest_bin_fitting_size(40) == 5) by (compute);
    }
    else if bin_idx == 6 {
        assert(smallest_bin_fitting_size(48) == 6) by (compute);
    }
    else if bin_idx == 7 {
        assert(smallest_bin_fitting_size(56) == 7) by (compute);
    }
    else if bin_idx == 8 {
        assert(smallest_bin_fitting_size(64) == 8) by (compute);
    }
    else if bin_idx == 9 {
        assert(smallest_bin_fitting_size(80) == 9) by (compute);
    }
    else if bin_idx == 10 {
        assert(smallest_bin_fitting_size(96) == 10) by (compute);
    }
    else if bin_idx == 11 {
        assert(smallest_bin_fitting_size(112) == 11) by (compute);
    }
    else if bin_idx == 12 {
        assert(smallest_bin_fitting_size(128) == 12) by (compute);
    }
    else if bin_idx == 13 {
        assert(smallest_bin_fitting_size(160) == 13) by (compute);
    }
    else if bin_idx == 14 {
        assert(smallest_bin_fitting_size(192) == 14) by (compute);
    }
    else if bin_idx == 15 {
        assert(smallest_bin_fitting_size(224) == 15) by (compute);
    }
    else if bin_idx == 16 {
        assert(smallest_bin_fitting_size(256) == 16) by (compute);
    }
    else if bin_idx == 17 {
        assert(smallest_bin_fitting_size(320) == 17) by (compute);
    }
    else if bin_idx == 18 {
        assert(smallest_bin_fitting_size(384) == 18) by (compute);
    }
    else if bin_idx == 19 {
        assert(smallest_bin_fitting_size(448) == 19) by (compute);
    }
    else if bin_idx == 20 {
        assert(smallest_bin_fitting_size(512) == 20) by (compute);
    }
    else if bin_idx == 21 {
        assert(smallest_bin_fitting_size(640) == 21) by (compute);
    }
    else if bin_idx == 22 {
        assert(smallest_bin_fitting_size(768) == 22) by (compute);
    }
    else if bin_idx == 23 {
        assert(smallest_bin_fitting_size(896) == 23) by (compute);
    }
    else if bin_idx == 24 {
        assert(smallest_bin_fitting_size(1024) == 24) by (compute);
    }
    else if bin_idx == 25 {
        assert(smallest_bin_fitting_size(1280) == 25) by (compute);
    }
    else if bin_idx == 26 {
        assert(smallest_bin_fitting_size(1536) == 26) by (compute);
    }
    else if bin_idx == 27 {
        assert(smallest_bin_fitting_size(1792) == 27) by (compute);
    }
    else if bin_idx == 28 {
        assert(smallest_bin_fitting_size(2048) == 28) by (compute);
    }
    else if bin_idx == 29 {
        assert(smallest_bin_fitting_size(2560) == 29) by (compute);
    }
    else if bin_idx == 30 {
        assert(smallest_bin_fitting_size(3072) == 30) by (compute);
    }
    else if bin_idx == 31 {
        assert(smallest_bin_fitting_size(3584) == 31) by (compute);
    }
    else if bin_idx == 32 {
        assert(smallest_bin_fitting_size(4096) == 32) by (compute);
    }
    else if bin_idx == 33 {
        assert(smallest_bin_fitting_size(5120) == 33) by (compute);
    }
    else if bin_idx == 34 {
        assert(smallest_bin_fitting_size(6144) == 34) by (compute);
    }
    else if bin_idx == 35 {
        assert(smallest_bin_fitting_size(7168) == 35) by (compute);
    }
    else if bin_idx == 36 {
        assert(smallest_bin_fitting_size(8192) == 36) by (compute);
    }
    else if bin_idx == 37 {
        assert(smallest_bin_fitting_size(10240) == 37) by (compute);
    }
    else if bin_idx == 38 {
        assert(smallest_bin_fitting_size(12288) == 38) by (compute);
    }
    else if bin_idx == 39 {
        assert(smallest_bin_fitting_size(14336) == 39) by (compute);
    }
    else if bin_idx == 40 {
        assert(smallest_bin_fitting_size(16384) == 40) by (compute);
    }
    else if bin_idx == 41 {
        assert(smallest_bin_fitting_size(20480) == 41) by (compute);
    }
    else if bin_idx == 42 {
        assert(smallest_bin_fitting_size(24576) == 42) by (compute);
    }
    else if bin_idx == 43 {
        assert(smallest_bin_fitting_size(28672) == 43) by (compute);
    }
    else if bin_idx == 44 {
        assert(smallest_bin_fitting_size(32768) == 44) by (compute);
    }
    else if bin_idx == 45 {
        assert(smallest_bin_fitting_size(40960) == 45) by (compute);
    }
    else if bin_idx == 46 {
        assert(smallest_bin_fitting_size(49152) == 46) by (compute);
    }
    else if bin_idx == 47 {
        assert(smallest_bin_fitting_size(57344) == 47) by (compute);
    }
    else if bin_idx == 48 {
        assert(smallest_bin_fitting_size(65536) == 48) by (compute);
    }
    else if bin_idx == 49 {
        assert(smallest_bin_fitting_size(81920) == 49) by (compute);
    }
    else if bin_idx == 50 {
        assert(smallest_bin_fitting_size(98304) == 50) by (compute);
    }
    else if bin_idx == 51 {
        assert(smallest_bin_fitting_size(114688) == 51) by (compute);
    }
    else if bin_idx == 52 {
        assert(smallest_bin_fitting_size(131072) == 52) by (compute);
    }
    else if bin_idx == 53 {
        assert(smallest_bin_fitting_size(163840) == 53) by (compute);
    }
    else if bin_idx == 54 {
        assert(smallest_bin_fitting_size(196608) == 54) by (compute);
    }
    else if bin_idx == 55 {
        assert(smallest_bin_fitting_size(229376) == 55) by (compute);
    }
    else if bin_idx == 56 {
        assert(smallest_bin_fitting_size(262144) == 56) by (compute);
    }
    else if bin_idx == 57 {
        assert(smallest_bin_fitting_size(327680) == 57) by (compute);
    }
    else if bin_idx == 58 {
        assert(smallest_bin_fitting_size(393216) == 58) by (compute);
    }
    else if bin_idx == 59 {
        assert(smallest_bin_fitting_size(458752) == 59) by (compute);
    }
    else if bin_idx == 60 {
        assert(smallest_bin_fitting_size(524288) == 60) by (compute);
    }
    else if bin_idx == 61 {
        assert(smallest_bin_fitting_size(655360) == 61) by (compute);
    }
    else if bin_idx == 62 {
        assert(smallest_bin_fitting_size(786432) == 62) by (compute);
    }
    else if bin_idx == 63 {
        assert(smallest_bin_fitting_size(917504) == 63) by (compute);
    }
    else if bin_idx == 64 {
        assert(smallest_bin_fitting_size(1048576) == 64) by (compute);
    }
    else if bin_idx == 65 {
        assert(smallest_bin_fitting_size(1310720) == 65) by (compute);
    }
    else if bin_idx == 66 {
        assert(smallest_bin_fitting_size(1572864) == 66) by (compute);
    }
    else if bin_idx == 67 {
        assert(smallest_bin_fitting_size(1835008) == 67) by (compute);
    }
    else if bin_idx == 68 {
        assert(smallest_bin_fitting_size(2097152) == 68) by (compute);
    }
    else if bin_idx == 69 {
        assert(smallest_bin_fitting_size(2621440) == 69) by (compute);
    }
    else if bin_idx == 70 {
        assert(smallest_bin_fitting_size(3145728) == 70) by (compute);
    }
    else if bin_idx == 71 {
        assert(smallest_bin_fitting_size(3670016) == 71) by (compute);
    }
    else if bin_idx == 72 {
        assert(smallest_bin_fitting_size(4194304) == 72) by (compute);
    }
    else if bin_idx == 73 {
        assert(smallest_bin_fitting_size(4194312) == 73) by (compute);
    }
    if bin_idx >= 2 {
        let size = size_of_bin(bin_idx) as int;
        assert(size % 8 == 0);
        assert((size + 7) / 8 == (size + 6) / 8);
        assert(smallest_bin_fitting_size(size - 1) == smallest_bin_fitting_size(size));
    }
}

}
