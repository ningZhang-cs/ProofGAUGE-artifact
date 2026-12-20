use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/mmu/defs.rs
pub open spec(checked) fn aligned(addr: nat, size: nat) -> bool {
    addr % size == 0
}

// File: extra.rs
pub proof fn mod_mult_zero_implies_mod_zero(a: nat, b: nat, c: nat)
    requires aligned(a, b * c), b > 0, c > 0
    ensures aligned(a, b), aligned(a / b, c)
{
    vstd::arithmetic::div_mod::lemma_mod_mod(a as int, b as int, c as int);
    assert(0int % (b as int) == 0);
    vstd::arithmetic::div_mod::lemma_div_denominator(a as int, b as int, c as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a as int, (b * c) as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod((a / b) as int, c as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a as int, b as int);
    assert((a / b) % c == 0) by (nonlinear_arith)
        requires b > 0, c > 0,
            a == (b * c) * (a / (b * c)) + a % (b * c),
            a % (b * c) == 0,
            a == b * (a / b) + a % b,
            a % b == 0,
            a / b == c * ((a / b) / c) + (a / b) % c,
            a / (b * c) == (a / b) / c;
}

}
