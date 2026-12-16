use vstd::prelude::*;


fn main() {}

verus! {

pub open spec fn pow2(i: int) -> nat
    decreases i
{
    if i <= 0 {
        1
    } else {
        pow2(i - 1) * 2
    }
}

proof fn shift_is_div(x:u64, shift:u64)
    requires 0 <= shift <= 64,
    ensures (if shift == 64 { 0nat } else { (x >> shift) as nat }) == x as nat / pow2(shift as int),
{
    if shift == 0 { assert(pow2(0) == 1) by (compute); assert(x >> 0 == x / 1u64) by (bit_vector); }
    if shift == 1 { assert(pow2(1) == 2) by (compute); assert(x >> 1 == x / 2u64) by (bit_vector); }
    if shift == 2 { assert(pow2(2) == 4) by (compute); assert(x >> 2 == x / 4u64) by (bit_vector); }
    if shift == 3 { assert(pow2(3) == 8) by (compute); assert(x >> 3 == x / 8u64) by (bit_vector); }
    if shift == 4 { assert(pow2(4) == 16) by (compute); assert(x >> 4 == x / 16u64) by (bit_vector); }
    if shift == 5 { assert(pow2(5) == 32) by (compute); assert(x >> 5 == x / 32u64) by (bit_vector); }
    if shift == 6 { assert(pow2(6) == 64) by (compute); assert(x >> 6 == x / 64u64) by (bit_vector); }
    if shift == 7 { assert(pow2(7) == 128) by (compute); assert(x >> 7 == x / 128u64) by (bit_vector); }
    if shift == 8 { assert(pow2(8) == 256) by (compute); assert(x >> 8 == x / 256u64) by (bit_vector); }
    if shift == 9 { assert(pow2(9) == 512) by (compute); assert(x >> 9 == x / 512u64) by (bit_vector); }
    if shift == 10 { assert(pow2(10) == 1024) by (compute); assert(x >> 10 == x / 1024u64) by (bit_vector); }
    if shift == 11 { assert(pow2(11) == 2048) by (compute); assert(x >> 11 == x / 2048u64) by (bit_vector); }
    if shift == 12 { assert(pow2(12) == 4096) by (compute); assert(x >> 12 == x / 4096u64) by (bit_vector); }
    if shift == 13 { assert(pow2(13) == 8192) by (compute); assert(x >> 13 == x / 8192u64) by (bit_vector); }
    if shift == 14 { assert(pow2(14) == 16384) by (compute); assert(x >> 14 == x / 16384u64) by (bit_vector); }
    if shift == 15 { assert(pow2(15) == 32768) by (compute); assert(x >> 15 == x / 32768u64) by (bit_vector); }
    if shift == 16 { assert(pow2(16) == 65536) by (compute); assert(x >> 16 == x / 65536u64) by (bit_vector); }
    if shift == 17 { assert(pow2(17) == 131072) by (compute); assert(x >> 17 == x / 131072u64) by (bit_vector); }
    if shift == 18 { assert(pow2(18) == 262144) by (compute); assert(x >> 18 == x / 262144u64) by (bit_vector); }
    if shift == 19 { assert(pow2(19) == 524288) by (compute); assert(x >> 19 == x / 524288u64) by (bit_vector); }
    if shift == 20 { assert(pow2(20) == 1048576) by (compute); assert(x >> 20 == x / 1048576u64) by (bit_vector); }
    if shift == 21 { assert(pow2(21) == 2097152) by (compute); assert(x >> 21 == x / 2097152u64) by (bit_vector); }
    if shift == 22 { assert(pow2(22) == 4194304) by (compute); assert(x >> 22 == x / 4194304u64) by (bit_vector); }
    if shift == 23 { assert(pow2(23) == 8388608) by (compute); assert(x >> 23 == x / 8388608u64) by (bit_vector); }
    if shift == 24 { assert(pow2(24) == 16777216) by (compute); assert(x >> 24 == x / 16777216u64) by (bit_vector); }
    if shift == 25 { assert(pow2(25) == 33554432) by (compute); assert(x >> 25 == x / 33554432u64) by (bit_vector); }
    if shift == 26 { assert(pow2(26) == 67108864) by (compute); assert(x >> 26 == x / 67108864u64) by (bit_vector); }
    if shift == 27 { assert(pow2(27) == 134217728) by (compute); assert(x >> 27 == x / 134217728u64) by (bit_vector); }
    if shift == 28 { assert(pow2(28) == 268435456) by (compute); assert(x >> 28 == x / 268435456u64) by (bit_vector); }
    if shift == 29 { assert(pow2(29) == 536870912) by (compute); assert(x >> 29 == x / 536870912u64) by (bit_vector); }
    if shift == 30 { assert(pow2(30) == 1073741824) by (compute); assert(x >> 30 == x / 1073741824u64) by (bit_vector); }
    if shift == 31 { assert(pow2(31) == 2147483648) by (compute); assert(x >> 31 == x / 2147483648u64) by (bit_vector); }
    if shift == 32 { assert(pow2(32) == 4294967296) by (compute); assert(x >> 32 == x / 4294967296u64) by (bit_vector); }
    if shift == 33 { assert(pow2(33) == 8589934592) by (compute); assert(x >> 33 == x / 8589934592u64) by (bit_vector); }
    if shift == 34 { assert(pow2(34) == 17179869184) by (compute); assert(x >> 34 == x / 17179869184u64) by (bit_vector); }
    if shift == 35 { assert(pow2(35) == 34359738368) by (compute); assert(x >> 35 == x / 34359738368u64) by (bit_vector); }
    if shift == 36 { assert(pow2(36) == 68719476736) by (compute); assert(x >> 36 == x / 68719476736u64) by (bit_vector); }
    if shift == 37 { assert(pow2(37) == 137438953472) by (compute); assert(x >> 37 == x / 137438953472u64) by (bit_vector); }
    if shift == 38 { assert(pow2(38) == 274877906944) by (compute); assert(x >> 38 == x / 274877906944u64) by (bit_vector); }
    if shift == 39 { assert(pow2(39) == 549755813888) by (compute); assert(x >> 39 == x / 549755813888u64) by (bit_vector); }
    if shift == 40 { assert(pow2(40) == 1099511627776) by (compute); assert(x >> 40 == x / 1099511627776u64) by (bit_vector); }
    if shift == 41 { assert(pow2(41) == 2199023255552) by (compute); assert(x >> 41 == x / 2199023255552u64) by (bit_vector); }
    if shift == 42 { assert(pow2(42) == 4398046511104) by (compute); assert(x >> 42 == x / 4398046511104u64) by (bit_vector); }
    if shift == 43 { assert(pow2(43) == 8796093022208) by (compute); assert(x >> 43 == x / 8796093022208u64) by (bit_vector); }
    if shift == 44 { assert(pow2(44) == 17592186044416) by (compute); assert(x >> 44 == x / 17592186044416u64) by (bit_vector); }
    if shift == 45 { assert(pow2(45) == 35184372088832) by (compute); assert(x >> 45 == x / 35184372088832u64) by (bit_vector); }
    if shift == 46 { assert(pow2(46) == 70368744177664) by (compute); assert(x >> 46 == x / 70368744177664u64) by (bit_vector); }
    if shift == 47 { assert(pow2(47) == 140737488355328) by (compute); assert(x >> 47 == x / 140737488355328u64) by (bit_vector); }
    if shift == 48 { assert(pow2(48) == 281474976710656) by (compute); assert(x >> 48 == x / 281474976710656u64) by (bit_vector); }
    if shift == 49 { assert(pow2(49) == 562949953421312) by (compute); assert(x >> 49 == x / 562949953421312u64) by (bit_vector); }
    if shift == 50 { assert(pow2(50) == 1125899906842624) by (compute); assert(x >> 50 == x / 1125899906842624u64) by (bit_vector); }
    if shift == 51 { assert(pow2(51) == 2251799813685248) by (compute); assert(x >> 51 == x / 2251799813685248u64) by (bit_vector); }
    if shift == 52 { assert(pow2(52) == 4503599627370496) by (compute); assert(x >> 52 == x / 4503599627370496u64) by (bit_vector); }
    if shift == 53 { assert(pow2(53) == 9007199254740992) by (compute); assert(x >> 53 == x / 9007199254740992u64) by (bit_vector); }
    if shift == 54 { assert(pow2(54) == 18014398509481984) by (compute); assert(x >> 54 == x / 18014398509481984u64) by (bit_vector); }
    if shift == 55 { assert(pow2(55) == 36028797018963968) by (compute); assert(x >> 55 == x / 36028797018963968u64) by (bit_vector); }
    if shift == 56 { assert(pow2(56) == 72057594037927936) by (compute); assert(x >> 56 == x / 72057594037927936u64) by (bit_vector); }
    if shift == 57 { assert(pow2(57) == 144115188075855872) by (compute); assert(x >> 57 == x / 144115188075855872u64) by (bit_vector); }
    if shift == 58 { assert(pow2(58) == 288230376151711744) by (compute); assert(x >> 58 == x / 288230376151711744u64) by (bit_vector); }
    if shift == 59 { assert(pow2(59) == 576460752303423488) by (compute); assert(x >> 59 == x / 576460752303423488u64) by (bit_vector); }
    if shift == 60 { assert(pow2(60) == 1152921504606846976) by (compute); assert(x >> 60 == x / 1152921504606846976u64) by (bit_vector); }
    if shift == 61 { assert(pow2(61) == 2305843009213693952) by (compute); assert(x >> 61 == x / 2305843009213693952u64) by (bit_vector); }
    if shift == 62 { assert(pow2(62) == 4611686018427387904) by (compute); assert(x >> 62 == x / 4611686018427387904u64) by (bit_vector); }
    if shift == 63 { assert(pow2(63) == 9223372036854775808) by (compute); assert(x >> 63 == x / 9223372036854775808u64) by (bit_vector); }
    if shift == 64 {
        assert(pow2(64) == 18446744073709551616) by (compute);
        assert(x as nat / 18446744073709551616 == 0) by (nonlinear_arith);
    }
}

}