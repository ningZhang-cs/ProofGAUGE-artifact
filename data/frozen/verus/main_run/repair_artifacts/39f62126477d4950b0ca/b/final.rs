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
    if shift == 64 {
        assert(pow2(64) == 18446744073709551616) by (compute);
        assert(x as nat / pow2(64) == 0);
    } else {
        lemma_pow2_matches(shift as nat);
        vstd::bits::lemma_u64_shr_is_div(x, shift);
    }
}

proof fn lemma_pow2_matches(n: nat)
    ensures pow2(n as int) == vstd::arithmetic::power2::pow2(n),
    decreases n,
{
    if n == 0 {
        reveal(vstd::arithmetic::power::pow);
        assert(vstd::arithmetic::power2::pow2(0) == 1) by (compute);
    } else {
        lemma_pow2_matches((n - 1) as nat);
        vstd::arithmetic::power2::lemma_pow2_unfold(n);
    }
}

}
