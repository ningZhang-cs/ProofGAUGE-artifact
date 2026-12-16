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
    requires 0 <= shift < 64,
    ensures
        x >> shift == x as nat / pow2(shift as int),
        x as nat % pow2(shift as int) < pow2(shift as int),
        x as nat == (x >> shift) as nat * pow2(shift as int)
            + x as nat % pow2(shift as int),
{
    proof_pow2_equiv(shift as nat);
    vstd::bits::lemma_u64_shr_is_div(x, shift);
    vstd::arithmetic::div_mod::lemma_mod_bound(x as int, pow2(shift as int) as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, pow2(shift as int) as int);
}

proof fn proof_pow2_equiv(n: nat)
    ensures pow2(n as int) == vstd::arithmetic::power2::pow2(n), pow2(n as int) > 0,
    decreases n,
{
    if n == 0 {
        reveal(vstd::arithmetic::power::pow);
        assert(vstd::arithmetic::power2::pow2(0) == 1) by (compute);
    } else {
        proof_pow2_equiv((n - 1) as nat);
        vstd::arithmetic::power2::lemma_pow2_unfold(n);
    }
}

}
