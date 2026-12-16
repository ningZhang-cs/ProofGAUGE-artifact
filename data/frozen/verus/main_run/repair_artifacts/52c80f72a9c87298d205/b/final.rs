use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/mmu/defs.rs
// Alignment is represented by a positive size and an integral block count.
pub open spec(checked) fn aligned(addr: nat, size: nat) -> bool {
    size > 0 && exists|blocks: nat| addr == #[trigger] (blocks * size)
}

// File: extra.rs
pub proof fn mod_mult_zero_implies_mod_zero(a: nat, b: nat, c: nat)
    requires aligned(a, b * c), b > 0, c > 0
    ensures aligned(a, b)
{
    let blocks = choose|blocks: nat| a == #[trigger] (blocks * (b * c));
    assert(blocks * (b * c) == (blocks * c) * b) by (nonlinear_arith);
    assert(aligned(a, b));
}

}
