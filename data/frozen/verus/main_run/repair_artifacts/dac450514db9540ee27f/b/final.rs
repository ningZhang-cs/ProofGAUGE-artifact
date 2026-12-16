use vstd::prelude::*;


fn main() {}

verus! {

pub open spec fn pow2(i: int) -> nat
    decreases i
{
    if i <= 0 {
        1
    } else if i == 1 {
        2
    } else {
        pow2(i / 2) * pow2(i - i / 2)
    }
}

proof fn shift_is_div(x:u64, shift:u64)
    requires 0 <= shift < 64,
    ensures x >> shift == x as nat / pow2(shift as int),
{
    lemma_pow2_matches(shift as nat);
    vstd::bits::lemma_u64_shr_is_div(x, shift);
}

proof fn lemma_pow2_matches(n: nat)
    ensures pow2(n as int) == vstd::arithmetic::power2::pow2(n),
    decreases n,
{
    if n == 0 {
        reveal(vstd::arithmetic::power::pow);
        assert(vstd::arithmetic::power2::pow2(0) == 1) by (compute);
    } else if n == 1 {
        vstd::arithmetic::power2::lemma_pow2_unfold(n);
        assert(vstd::arithmetic::power2::pow2(0) == 1) by (compute);
    } else {
        let a = (n / 2) as nat;
        let b = (n - n / 2) as nat;
        assert(a < n && b < n);
        lemma_pow2_matches(a);
        lemma_pow2_matches(b);
        vstd::arithmetic::power2::lemma_pow2_adds(a, b);
        assert(a + b == n);
    }
}

}
