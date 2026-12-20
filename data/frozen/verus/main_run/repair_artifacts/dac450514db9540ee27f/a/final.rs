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
    proof_pow2_equiv(shift as nat);
    vstd::bits::lemma_u64_shr_is_div(x, shift);
}

proof fn pow2_add(a: nat, b: nat)
    ensures vstd::arithmetic::power2::pow2(a + b)
        == vstd::arithmetic::power2::pow2(a) * vstd::arithmetic::power2::pow2(b),
    decreases a,
{
    reveal(vstd::arithmetic::power::pow);
    if a == 0 {
        assert(vstd::arithmetic::power2::pow2(0) == 1) by (compute);
    } else {
        pow2_add((a - 1) as nat, b);
        vstd::arithmetic::power2::lemma_pow2_unfold(a);
        vstd::arithmetic::power2::lemma_pow2_unfold(a + b);
        let x = vstd::arithmetic::power2::pow2((a - 1) as nat) as int;
        let y = vstd::arithmetic::power2::pow2(b) as int;
        assert((2 * x) * y == 2 * (x * y)) by (nonlinear_arith);
    }
}

proof fn proof_pow2_equiv(n: nat)
    ensures pow2(n as int) == vstd::arithmetic::power2::pow2(n),
    decreases n,
{
    reveal(vstd::arithmetic::power::pow);
    if n == 0 {
        assert(vstd::arithmetic::power2::pow2(0) == 1) by (compute);
    } else if n == 1 {
        assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
    } else {
        let a = (n / 2) as nat;
        let b = (n - n / 2) as nat;
        proof_pow2_equiv(a);
        proof_pow2_equiv(b);
        pow2_add(a, b);
    }
}

}
