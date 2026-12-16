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
    assert(b*c > 0) by (nonlinear_arith) requires b > 0, c > 0;
    assert(a == (a / (b*c)) * (b*c) + a % (b*c)) by (nonlinear_arith) requires b*c > 0;
    assert(a == ((a / (b*c))*c)*b) by (nonlinear_arith) requires a == (a / (b*c)) * (b*c);
    assert(a % b == 0) by (nonlinear_arith) requires b > 0, a == ((a / (b*c))*c)*b;
    assert(a == ((a / (b*c))*b)*c) by (nonlinear_arith) requires a == (a / (b*c)) * (b*c);
    assert(a % c == 0) by (nonlinear_arith) requires c > 0, a == ((a / (b*c))*b)*c;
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
