use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/mmu/defs.rs
pub open spec(checked) fn aligned(addr: nat, size: nat) -> bool {
    addr % size == 0
}

// File: extra.rs
pub proof fn mod_mult_zero_implies_mod_zero(a: nat, b: nat, c: nat)
    requires b > 0, (c > 0 && aligned(a, b * c)) || (c == 0 && a == 0)
    ensures aligned(a, b)
{
    if c > 0 {
        vstd::arithmetic::div_mod::lemma_mod_mod(a as int, b as int, c as int);
        assert(0int % (b as int) == 0);
    } else {
        assert(a == 0);
        assert(0int % (b as int) == 0);
    }
}

}
