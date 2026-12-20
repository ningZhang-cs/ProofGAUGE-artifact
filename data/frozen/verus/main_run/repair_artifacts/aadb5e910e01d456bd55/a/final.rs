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
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a as int, (b * c) as int);
    let q = a / (b * c);
    assert(a == q * (b * c));
    assert(q * (b * c) == (q * c) * b) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish((q * c) as int, b as int);
    assert(b * (q * c) == a) by (nonlinear_arith)
        requires a == (q * c) * b;
    assert((b * (q * c)) / b == q * c);
    assert(a / b == q * c);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(q as int, 0, c as int);
    assert(q * c == c * q) by (nonlinear_arith);
    assert((c * q) % c == 0);
    assert((q * c) % c == 0);
}

}
