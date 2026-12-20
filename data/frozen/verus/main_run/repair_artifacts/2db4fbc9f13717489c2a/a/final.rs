use vstd::prelude::*;

fn main() {}

verus!{

global size_of usize == 8;

// File: spec_t/mmu/defs.rs
#[verifier(external_body)]
pub const MAX_PHYADDR_WIDTH: usize = 52;

pub axiom fn axiom_max_phyaddr_width_facts()
    ensures
        32 <= MAX_PHYADDR_WIDTH <= 52,
        ;

pub spec const MAX_PHYADDR_SPEC: usize = ((1usize << MAX_PHYADDR_WIDTH) - 0x1000usize) as usize;

#[verifier::when_used_as_spec(MAX_PHYADDR_SPEC)]
pub exec const MAX_PHYADDR: usize ensures MAX_PHYADDR == MAX_PHYADDR_SPEC {
    proof {
        axiom_max_phyaddr_width_facts();
    }
    assert(1usize << 32 == 0x100000000) by (compute);
    assert(forall|m:usize,n:usize|  n < m < 64 ==> 1usize << n < 1usize << m) by (bit_vector);
    (1usize << MAX_PHYADDR_WIDTH) - 0x1000usize
}

// File: definitions_u.rs
pub proof fn lemma_maxphyaddr_facts()
    ensures
        0xFFFFF000 <= MAX_PHYADDR <= 0xFFFFFFFFFF000,
        MAX_PHYADDR & 0xFFF == 0,
{
    axiom_max_phyaddr_width_facts();
    assert(32 <= MAX_PHYADDR_WIDTH <= 52);
    let width = MAX_PHYADDR_WIDTH;
    assert(32 <= width <= 52 ==>
        0xFFFFF000usize <= (1usize << width) - 0x1000usize <= 0xFFFFFFFFFF000usize
        && (((1usize << width) - 0x1000usize) as usize) & 0xFFFusize == 0) by (bit_vector);
}


}
