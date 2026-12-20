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
    ensures aligned(a, b), aligned(a, c)
{
    vstd::arithmetic::div_mod::lemma_mod_mod(a as int, b as int, c as int);
    assert(0int % (b as int) == 0);
    assert(b * c == c * b) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mod_mod(a as int, c as int, b as int);
    assert(0int % (c as int) == 0);
}

// Return the alignment status for each factor at runtime.
pub fn factor_alignment(a: u64, b: u64, c: u64) -> (result: (bool, bool))
    requires b > 0, c > 0, aligned(a as nat, (b as nat) * (c as nat))
    ensures result.0 && result.1
{
    proof { mod_mult_zero_implies_mod_zero(a as nat, b as nat, c as nat); }
    (a % b == 0, a % c == 0)
}

}
