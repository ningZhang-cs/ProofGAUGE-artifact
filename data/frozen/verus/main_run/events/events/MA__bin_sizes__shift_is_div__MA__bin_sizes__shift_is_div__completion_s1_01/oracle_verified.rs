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

proof fn pow2_matches(n: nat)
    ensures pow2(n as int) == vstd::arithmetic::power2::pow2(n),
    decreases n,
{
    reveal(vstd::arithmetic::power2::pow2);
    reveal(vstd::arithmetic::power::pow);
    if n > 0 {
        pow2_matches((n - 1) as nat);
        vstd::arithmetic::power2::lemma_pow2_adds((n - 1) as nat, 1);
        assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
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
    pow2_matches(shift as nat);
    vstd::bits::lemma_u64_shr_is_div(x, shift);
    vstd::arithmetic::power2::lemma_pow2_pos(shift as nat);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, pow2(shift as int) as int);
}

}