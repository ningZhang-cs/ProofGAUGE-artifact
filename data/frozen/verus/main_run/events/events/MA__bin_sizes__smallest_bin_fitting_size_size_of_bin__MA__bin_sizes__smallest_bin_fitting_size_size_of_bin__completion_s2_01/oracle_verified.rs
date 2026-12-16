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

proof fn bin_case_1()
    ensures smallest_bin_fitting_size(size_of_bin(1) as int) == 1,
        smallest_bin_fitting_payload(size_of_bin(1) as int - 9) == 1,
{
    lemma_bin_sizes_constants();
}
proof fn bin_case_2()
    ensures smallest_bin_fitting_size(size_of_bin(2) as int) == 2,
        smallest_bin_fitting_payload(size_of_bin(2) as int - 9) == 2,
{
    lemma_bin_sizes_constants();
}
proof fn bin_case_3()
    ensures smallest_bin_fitting_size(size_of_bin(3) as int) == 3,
        smallest_bin_fitting_payload(size_of_bin(3) as int - 9) == 3,
{
    lemma_bin_sizes_constants();
}
proof fn bin_case_4()
    ensures smallest_bin_fitting_size(size_of_bin(4) as int) == 4,
        smallest_bin_fitting_payload(size_of_bin(4) as int - 9) == 4,
{
    lemma_bin_sizes_constants();
}
proof fn bin_case_5()
    ensures smallest_bin_fitting_size(size_of_bin(5) as int) == 5,
        smallest_bin_fitting_payload(size_of_bin(5) as int - 9) == 5,
{
    lemma_bin_sizes_constants();
}
proof fn bin_case_6()
    ensures smallest_bin_fitting_size(size_of_bin(6) as int) == 6,
        smallest_bin_fitting_payload(size_of_bin(6) as int - 9) == 6,
{
    lemma_bin_sizes_constants();
}
proof fn bin_case_7()
    ensures smallest_bin_fitting_size(size_of_bin(7) as int) == 7,
        smallest_bin_fitting_payload(size_of_bin(7) as int - 9) == 7,
{
    lemma_bin_sizes_constants();
}
proof fn bin_case_8()
    ensures smallest_bin_fitting_size(size_of_bin(8) as int) == 8,
        smallest_bin_fitting_payload(size_of_bin(8) as int - 9) == 8,
{
    lemma_bin_sizes_constants();
}
proof fn bin_case_9()
    ensures smallest_bin_fitting_size(size_of_bin(9) as int) == 9,
        smallest_bin_fitting_payload(size_of_bin(9) as int - 9) == 9,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(9u64) == 60) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((9u64 >> 1u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_10()
    ensures smallest_bin_fitting_size(size_of_bin(10) as int) == 10,
        smallest_bin_fitting_payload(size_of_bin(10) as int - 9) == 10,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(11u64) == 60) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((11u64 >> 1u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_11()
    ensures smallest_bin_fitting_size(size_of_bin(11) as int) == 11,
        smallest_bin_fitting_payload(size_of_bin(11) as int - 9) == 11,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(13u64) == 60) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((13u64 >> 1u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_12()
    ensures smallest_bin_fitting_size(size_of_bin(12) as int) == 12,
        smallest_bin_fitting_payload(size_of_bin(12) as int - 9) == 12,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(15u64) == 60) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((15u64 >> 1u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_13()
    ensures smallest_bin_fitting_size(size_of_bin(13) as int) == 13,
        smallest_bin_fitting_payload(size_of_bin(13) as int - 9) == 13,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(19u64) == 59) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((19u64 >> 2u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_14()
    ensures smallest_bin_fitting_size(size_of_bin(14) as int) == 14,
        smallest_bin_fitting_payload(size_of_bin(14) as int - 9) == 14,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(23u64) == 59) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((23u64 >> 2u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_15()
    ensures smallest_bin_fitting_size(size_of_bin(15) as int) == 15,
        smallest_bin_fitting_payload(size_of_bin(15) as int - 9) == 15,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(27u64) == 59) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((27u64 >> 2u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_16()
    ensures smallest_bin_fitting_size(size_of_bin(16) as int) == 16,
        smallest_bin_fitting_payload(size_of_bin(16) as int - 9) == 16,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(31u64) == 59) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((31u64 >> 2u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_17()
    ensures smallest_bin_fitting_size(size_of_bin(17) as int) == 17,
        smallest_bin_fitting_payload(size_of_bin(17) as int - 9) == 17,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(39u64) == 58) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((39u64 >> 3u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_18()
    ensures smallest_bin_fitting_size(size_of_bin(18) as int) == 18,
        smallest_bin_fitting_payload(size_of_bin(18) as int - 9) == 18,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(47u64) == 58) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((47u64 >> 3u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_19()
    ensures smallest_bin_fitting_size(size_of_bin(19) as int) == 19,
        smallest_bin_fitting_payload(size_of_bin(19) as int - 9) == 19,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(55u64) == 58) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((55u64 >> 3u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_20()
    ensures smallest_bin_fitting_size(size_of_bin(20) as int) == 20,
        smallest_bin_fitting_payload(size_of_bin(20) as int - 9) == 20,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(63u64) == 58) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((63u64 >> 3u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_21()
    ensures smallest_bin_fitting_size(size_of_bin(21) as int) == 21,
        smallest_bin_fitting_payload(size_of_bin(21) as int - 9) == 21,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(79u64) == 57) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((79u64 >> 4u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_22()
    ensures smallest_bin_fitting_size(size_of_bin(22) as int) == 22,
        smallest_bin_fitting_payload(size_of_bin(22) as int - 9) == 22,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(95u64) == 57) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((95u64 >> 4u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_23()
    ensures smallest_bin_fitting_size(size_of_bin(23) as int) == 23,
        smallest_bin_fitting_payload(size_of_bin(23) as int - 9) == 23,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(111u64) == 57) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((111u64 >> 4u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_24()
    ensures smallest_bin_fitting_size(size_of_bin(24) as int) == 24,
        smallest_bin_fitting_payload(size_of_bin(24) as int - 9) == 24,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(127u64) == 57) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((127u64 >> 4u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_25()
    ensures smallest_bin_fitting_size(size_of_bin(25) as int) == 25,
        smallest_bin_fitting_payload(size_of_bin(25) as int - 9) == 25,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(159u64) == 56) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((159u64 >> 5u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_26()
    ensures smallest_bin_fitting_size(size_of_bin(26) as int) == 26,
        smallest_bin_fitting_payload(size_of_bin(26) as int - 9) == 26,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(191u64) == 56) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((191u64 >> 5u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_27()
    ensures smallest_bin_fitting_size(size_of_bin(27) as int) == 27,
        smallest_bin_fitting_payload(size_of_bin(27) as int - 9) == 27,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(223u64) == 56) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((223u64 >> 5u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_28()
    ensures smallest_bin_fitting_size(size_of_bin(28) as int) == 28,
        smallest_bin_fitting_payload(size_of_bin(28) as int - 9) == 28,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(255u64) == 56) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((255u64 >> 5u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_29()
    ensures smallest_bin_fitting_size(size_of_bin(29) as int) == 29,
        smallest_bin_fitting_payload(size_of_bin(29) as int - 9) == 29,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(319u64) == 55) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((319u64 >> 6u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_30()
    ensures smallest_bin_fitting_size(size_of_bin(30) as int) == 30,
        smallest_bin_fitting_payload(size_of_bin(30) as int - 9) == 30,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(383u64) == 55) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((383u64 >> 6u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_31()
    ensures smallest_bin_fitting_size(size_of_bin(31) as int) == 31,
        smallest_bin_fitting_payload(size_of_bin(31) as int - 9) == 31,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(447u64) == 55) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((447u64 >> 6u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_32()
    ensures smallest_bin_fitting_size(size_of_bin(32) as int) == 32,
        smallest_bin_fitting_payload(size_of_bin(32) as int - 9) == 32,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(511u64) == 55) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((511u64 >> 6u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_33()
    ensures smallest_bin_fitting_size(size_of_bin(33) as int) == 33,
        smallest_bin_fitting_payload(size_of_bin(33) as int - 9) == 33,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(639u64) == 54) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((639u64 >> 7u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_34()
    ensures smallest_bin_fitting_size(size_of_bin(34) as int) == 34,
        smallest_bin_fitting_payload(size_of_bin(34) as int - 9) == 34,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(767u64) == 54) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((767u64 >> 7u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_35()
    ensures smallest_bin_fitting_size(size_of_bin(35) as int) == 35,
        smallest_bin_fitting_payload(size_of_bin(35) as int - 9) == 35,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(895u64) == 54) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((895u64 >> 7u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_36()
    ensures smallest_bin_fitting_size(size_of_bin(36) as int) == 36,
        smallest_bin_fitting_payload(size_of_bin(36) as int - 9) == 36,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(1023u64) == 54) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((1023u64 >> 7u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_37()
    ensures smallest_bin_fitting_size(size_of_bin(37) as int) == 37,
        smallest_bin_fitting_payload(size_of_bin(37) as int - 9) == 37,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(1279u64) == 53) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((1279u64 >> 8u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_38()
    ensures smallest_bin_fitting_size(size_of_bin(38) as int) == 38,
        smallest_bin_fitting_payload(size_of_bin(38) as int - 9) == 38,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(1535u64) == 53) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((1535u64 >> 8u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_39()
    ensures smallest_bin_fitting_size(size_of_bin(39) as int) == 39,
        smallest_bin_fitting_payload(size_of_bin(39) as int - 9) == 39,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(1791u64) == 53) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((1791u64 >> 8u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_40()
    ensures smallest_bin_fitting_size(size_of_bin(40) as int) == 40,
        smallest_bin_fitting_payload(size_of_bin(40) as int - 9) == 40,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(2047u64) == 53) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((2047u64 >> 8u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_41()
    ensures smallest_bin_fitting_size(size_of_bin(41) as int) == 41,
        smallest_bin_fitting_payload(size_of_bin(41) as int - 9) == 41,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(2559u64) == 52) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((2559u64 >> 9u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_42()
    ensures smallest_bin_fitting_size(size_of_bin(42) as int) == 42,
        smallest_bin_fitting_payload(size_of_bin(42) as int - 9) == 42,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(3071u64) == 52) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((3071u64 >> 9u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_43()
    ensures smallest_bin_fitting_size(size_of_bin(43) as int) == 43,
        smallest_bin_fitting_payload(size_of_bin(43) as int - 9) == 43,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(3583u64) == 52) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((3583u64 >> 9u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_44()
    ensures smallest_bin_fitting_size(size_of_bin(44) as int) == 44,
        smallest_bin_fitting_payload(size_of_bin(44) as int - 9) == 44,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(4095u64) == 52) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((4095u64 >> 9u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_45()
    ensures smallest_bin_fitting_size(size_of_bin(45) as int) == 45,
        smallest_bin_fitting_payload(size_of_bin(45) as int - 9) == 45,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(5119u64) == 51) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((5119u64 >> 10u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_46()
    ensures smallest_bin_fitting_size(size_of_bin(46) as int) == 46,
        smallest_bin_fitting_payload(size_of_bin(46) as int - 9) == 46,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(6143u64) == 51) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((6143u64 >> 10u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_47()
    ensures smallest_bin_fitting_size(size_of_bin(47) as int) == 47,
        smallest_bin_fitting_payload(size_of_bin(47) as int - 9) == 47,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(7167u64) == 51) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((7167u64 >> 10u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_48()
    ensures smallest_bin_fitting_size(size_of_bin(48) as int) == 48,
        smallest_bin_fitting_payload(size_of_bin(48) as int - 9) == 48,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(8191u64) == 51) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((8191u64 >> 10u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_49()
    ensures smallest_bin_fitting_size(size_of_bin(49) as int) == 49,
        smallest_bin_fitting_payload(size_of_bin(49) as int - 9) == 49,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(10239u64) == 50) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((10239u64 >> 11u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_50()
    ensures smallest_bin_fitting_size(size_of_bin(50) as int) == 50,
        smallest_bin_fitting_payload(size_of_bin(50) as int - 9) == 50,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(12287u64) == 50) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((12287u64 >> 11u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_51()
    ensures smallest_bin_fitting_size(size_of_bin(51) as int) == 51,
        smallest_bin_fitting_payload(size_of_bin(51) as int - 9) == 51,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(14335u64) == 50) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((14335u64 >> 11u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_52()
    ensures smallest_bin_fitting_size(size_of_bin(52) as int) == 52,
        smallest_bin_fitting_payload(size_of_bin(52) as int - 9) == 52,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(16383u64) == 50) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((16383u64 >> 11u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_53()
    ensures smallest_bin_fitting_size(size_of_bin(53) as int) == 53,
        smallest_bin_fitting_payload(size_of_bin(53) as int - 9) == 53,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(20479u64) == 49) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((20479u64 >> 12u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_54()
    ensures smallest_bin_fitting_size(size_of_bin(54) as int) == 54,
        smallest_bin_fitting_payload(size_of_bin(54) as int - 9) == 54,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(24575u64) == 49) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((24575u64 >> 12u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_55()
    ensures smallest_bin_fitting_size(size_of_bin(55) as int) == 55,
        smallest_bin_fitting_payload(size_of_bin(55) as int - 9) == 55,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(28671u64) == 49) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((28671u64 >> 12u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_56()
    ensures smallest_bin_fitting_size(size_of_bin(56) as int) == 56,
        smallest_bin_fitting_payload(size_of_bin(56) as int - 9) == 56,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(32767u64) == 49) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((32767u64 >> 12u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_57()
    ensures smallest_bin_fitting_size(size_of_bin(57) as int) == 57,
        smallest_bin_fitting_payload(size_of_bin(57) as int - 9) == 57,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(40959u64) == 48) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((40959u64 >> 13u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_58()
    ensures smallest_bin_fitting_size(size_of_bin(58) as int) == 58,
        smallest_bin_fitting_payload(size_of_bin(58) as int - 9) == 58,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(49151u64) == 48) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((49151u64 >> 13u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_59()
    ensures smallest_bin_fitting_size(size_of_bin(59) as int) == 59,
        smallest_bin_fitting_payload(size_of_bin(59) as int - 9) == 59,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(57343u64) == 48) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((57343u64 >> 13u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_60()
    ensures smallest_bin_fitting_size(size_of_bin(60) as int) == 60,
        smallest_bin_fitting_payload(size_of_bin(60) as int - 9) == 60,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(65535u64) == 48) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((65535u64 >> 13u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_61()
    ensures smallest_bin_fitting_size(size_of_bin(61) as int) == 61,
        smallest_bin_fitting_payload(size_of_bin(61) as int - 9) == 61,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(81919u64) == 47) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((81919u64 >> 14u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_62()
    ensures smallest_bin_fitting_size(size_of_bin(62) as int) == 62,
        smallest_bin_fitting_payload(size_of_bin(62) as int - 9) == 62,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(98303u64) == 47) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((98303u64 >> 14u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_63()
    ensures smallest_bin_fitting_size(size_of_bin(63) as int) == 63,
        smallest_bin_fitting_payload(size_of_bin(63) as int - 9) == 63,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(114687u64) == 47) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((114687u64 >> 14u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_64()
    ensures smallest_bin_fitting_size(size_of_bin(64) as int) == 64,
        smallest_bin_fitting_payload(size_of_bin(64) as int - 9) == 64,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(131071u64) == 47) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((131071u64 >> 14u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_65()
    ensures smallest_bin_fitting_size(size_of_bin(65) as int) == 65,
        smallest_bin_fitting_payload(size_of_bin(65) as int - 9) == 65,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(163839u64) == 46) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((163839u64 >> 15u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_66()
    ensures smallest_bin_fitting_size(size_of_bin(66) as int) == 66,
        smallest_bin_fitting_payload(size_of_bin(66) as int - 9) == 66,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(196607u64) == 46) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((196607u64 >> 15u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_67()
    ensures smallest_bin_fitting_size(size_of_bin(67) as int) == 67,
        smallest_bin_fitting_payload(size_of_bin(67) as int - 9) == 67,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(229375u64) == 46) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((229375u64 >> 15u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_68()
    ensures smallest_bin_fitting_size(size_of_bin(68) as int) == 68,
        smallest_bin_fitting_payload(size_of_bin(68) as int - 9) == 68,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(262143u64) == 46) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((262143u64 >> 15u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_69()
    ensures smallest_bin_fitting_size(size_of_bin(69) as int) == 69,
        smallest_bin_fitting_payload(size_of_bin(69) as int - 9) == 69,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(327679u64) == 45) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((327679u64 >> 16u64) as u8 & 3u8) == 0u8) by (bit_vector);
}
proof fn bin_case_70()
    ensures smallest_bin_fitting_size(size_of_bin(70) as int) == 70,
        smallest_bin_fitting_payload(size_of_bin(70) as int - 9) == 70,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(393215u64) == 45) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((393215u64 >> 16u64) as u8 & 3u8) == 1u8) by (bit_vector);
}
proof fn bin_case_71()
    ensures smallest_bin_fitting_size(size_of_bin(71) as int) == 71,
        smallest_bin_fitting_payload(size_of_bin(71) as int - 9) == 71,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(458751u64) == 45) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((458751u64 >> 16u64) as u8 & 3u8) == 2u8) by (bit_vector);
}
proof fn bin_case_72()
    ensures smallest_bin_fitting_size(size_of_bin(72) as int) == 72,
        smallest_bin_fitting_payload(size_of_bin(72) as int - 9) == 72,
{
    lemma_bin_sizes_constants();
    assert(u64_leading_zeros(524287u64) == 45) by { reveal_with_fuel(u64_leading_zeros, 24); }
    assert(((524287u64 >> 16u64) as u8 & 3u8) == 3u8) by (bit_vector);
}
proof fn bin_case_73()
    ensures smallest_bin_fitting_size(size_of_bin(73) as int) == 73,
        smallest_bin_fitting_payload(size_of_bin(73) as int - 9) == 73,
{
    lemma_bin_sizes_constants();
}
pub proof fn smallest_bin_fitting_size_size_of_bin(bin_idx: int)
    requires valid_bin_idx(bin_idx),
    ensures smallest_bin_fitting_size(size_of_bin(bin_idx) as int) == bin_idx,
        bin_idx >= 2 ==> smallest_bin_fitting_payload(size_of_bin(bin_idx) as int - 9) == bin_idx,
{
    if bin_idx == 1 { bin_case_1(); }
    else if bin_idx == 2 { bin_case_2(); }
    else if bin_idx == 3 { bin_case_3(); }
    else if bin_idx == 4 { bin_case_4(); }
    else if bin_idx == 5 { bin_case_5(); }
    else if bin_idx == 6 { bin_case_6(); }
    else if bin_idx == 7 { bin_case_7(); }
    else if bin_idx == 8 { bin_case_8(); }
    else if bin_idx == 9 { bin_case_9(); }
    else if bin_idx == 10 { bin_case_10(); }
    else if bin_idx == 11 { bin_case_11(); }
    else if bin_idx == 12 { bin_case_12(); }
    else if bin_idx == 13 { bin_case_13(); }
    else if bin_idx == 14 { bin_case_14(); }
    else if bin_idx == 15 { bin_case_15(); }
    else if bin_idx == 16 { bin_case_16(); }
    else if bin_idx == 17 { bin_case_17(); }
    else if bin_idx == 18 { bin_case_18(); }
    else if bin_idx == 19 { bin_case_19(); }
    else if bin_idx == 20 { bin_case_20(); }
    else if bin_idx == 21 { bin_case_21(); }
    else if bin_idx == 22 { bin_case_22(); }
    else if bin_idx == 23 { bin_case_23(); }
    else if bin_idx == 24 { bin_case_24(); }
    else if bin_idx == 25 { bin_case_25(); }
    else if bin_idx == 26 { bin_case_26(); }
    else if bin_idx == 27 { bin_case_27(); }
    else if bin_idx == 28 { bin_case_28(); }
    else if bin_idx == 29 { bin_case_29(); }
    else if bin_idx == 30 { bin_case_30(); }
    else if bin_idx == 31 { bin_case_31(); }
    else if bin_idx == 32 { bin_case_32(); }
    else if bin_idx == 33 { bin_case_33(); }
    else if bin_idx == 34 { bin_case_34(); }
    else if bin_idx == 35 { bin_case_35(); }
    else if bin_idx == 36 { bin_case_36(); }
    else if bin_idx == 37 { bin_case_37(); }
    else if bin_idx == 38 { bin_case_38(); }
    else if bin_idx == 39 { bin_case_39(); }
    else if bin_idx == 40 { bin_case_40(); }
    else if bin_idx == 41 { bin_case_41(); }
    else if bin_idx == 42 { bin_case_42(); }
    else if bin_idx == 43 { bin_case_43(); }
    else if bin_idx == 44 { bin_case_44(); }
    else if bin_idx == 45 { bin_case_45(); }
    else if bin_idx == 46 { bin_case_46(); }
    else if bin_idx == 47 { bin_case_47(); }
    else if bin_idx == 48 { bin_case_48(); }
    else if bin_idx == 49 { bin_case_49(); }
    else if bin_idx == 50 { bin_case_50(); }
    else if bin_idx == 51 { bin_case_51(); }
    else if bin_idx == 52 { bin_case_52(); }
    else if bin_idx == 53 { bin_case_53(); }
    else if bin_idx == 54 { bin_case_54(); }
    else if bin_idx == 55 { bin_case_55(); }
    else if bin_idx == 56 { bin_case_56(); }
    else if bin_idx == 57 { bin_case_57(); }
    else if bin_idx == 58 { bin_case_58(); }
    else if bin_idx == 59 { bin_case_59(); }
    else if bin_idx == 60 { bin_case_60(); }
    else if bin_idx == 61 { bin_case_61(); }
    else if bin_idx == 62 { bin_case_62(); }
    else if bin_idx == 63 { bin_case_63(); }
    else if bin_idx == 64 { bin_case_64(); }
    else if bin_idx == 65 { bin_case_65(); }
    else if bin_idx == 66 { bin_case_66(); }
    else if bin_idx == 67 { bin_case_67(); }
    else if bin_idx == 68 { bin_case_68(); }
    else if bin_idx == 69 { bin_case_69(); }
    else if bin_idx == 70 { bin_case_70(); }
    else if bin_idx == 71 { bin_case_71(); }
    else if bin_idx == 72 { bin_case_72(); }
    else if bin_idx == 73 { bin_case_73(); }
}
}
