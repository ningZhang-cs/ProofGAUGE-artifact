use vstd::prelude::*;

fn main() {}

verus!{

global size_of usize == 8;

// File: spec_t/mmu/translation.rs

#[allow(repr_transparent_external_private_fields)]
// An entry in any page directory (i.e. in PML4, PDPT, PD or PT)
#[repr(transparent)]
pub struct PDE {
    pub entry: usize,
    pub layer: Ghost<nat>,
}

// layer:
// 0 -> PML4
// 1 -> PDPT, Page Directory Pointer Table
// 2 -> PD, Page Directory
// 3 -> PT, Page Table
// MASK_FLAG_* are flags valid for entries at all levels.

pub const MASK_FLAG_P: usize = bit!(0usize);

pub const MASK_FLAG_RW: usize = bit!(1usize);

pub const MASK_FLAG_US: usize = bit!(2usize);

pub const MASK_FLAG_PWT: usize = bit!(3usize);

pub const MASK_FLAG_PCD: usize = bit!(4usize);

pub const MASK_FLAG_XD: usize = bit!(63usize);

// MASK_PG_FLAG_* are flags valid for all page mapping entries, unless a specialized version for that
// layer exists, e.g. for layer 3 MASK_L3_PG_FLAG_PAT is used rather than MASK_PG_FLAG_PAT.

pub const MASK_PG_FLAG_G: usize = bit!(8usize);

pub const MASK_PG_FLAG_PAT: usize = bit!(12usize);

pub const MASK_L1_PG_FLAG_PS: usize = bit!(7usize);

pub const MASK_L2_PG_FLAG_PS: usize = bit!(7usize);

pub const MASK_L3_PG_FLAG_PAT: usize = bit!(7usize);

pub spec const MASK_ADDR_SPEC: usize = bitmask_inc!(12usize, MAX_PHYADDR_WIDTH - 1);

#[verifier::when_used_as_spec(MASK_ADDR_SPEC)]
pub exec const MASK_ADDR: usize ensures MASK_ADDR == MASK_ADDR_SPEC {
    proof {
        axiom_max_phyaddr_width_facts();
    }
    bitmask_inc!(12usize, MAX_PHYADDR_WIDTH - 1)
}

pub spec const MASK_L1_PG_ADDR_SPEC: usize = bitmask_inc!(30usize, MAX_PHYADDR_WIDTH - 1);
#[verifier::when_used_as_spec(MASK_L1_PG_ADDR_SPEC)]
pub exec const MASK_L1_PG_ADDR: usize ensures MASK_L1_PG_ADDR == MASK_L1_PG_ADDR_SPEC {
    proof {
        axiom_max_phyaddr_width_facts();
    }
    bitmask_inc!(30usize, MAX_PHYADDR_WIDTH - 1)
}


pub spec const MASK_L2_PG_ADDR_SPEC: usize = bitmask_inc!(21usize, MAX_PHYADDR_WIDTH - 1);
#[verifier::when_used_as_spec(MASK_L2_PG_ADDR_SPEC)]
pub exec const MASK_L2_PG_ADDR: usize ensures MASK_L2_PG_ADDR == MASK_L2_PG_ADDR_SPEC {
    proof {
        axiom_max_phyaddr_width_facts();
    }
    bitmask_inc!(21usize, MAX_PHYADDR_WIDTH - 1)
}


pub spec const MASK_L3_PG_ADDR_SPEC: usize = bitmask_inc!(12usize, MAX_PHYADDR_WIDTH - 1);

#[verifier::when_used_as_spec(MASK_L3_PG_ADDR_SPEC)]
pub exec const MASK_L3_PG_ADDR: usize ensures MASK_L3_PG_ADDR == MASK_L3_PG_ADDR_SPEC {
    proof {
        axiom_max_phyaddr_width_facts();
    }
    bitmask_inc!(12usize, MAX_PHYADDR_WIDTH - 1)
}



// File: spec_t/mmu/defs.rs
#[verifier(external_body)]
pub const MAX_PHYADDR_WIDTH: usize = 52;

pub axiom fn axiom_max_phyaddr_width_facts()
    ensures
        32 <= MAX_PHYADDR_WIDTH <= 52,
;

macro_rules! bitmask_inc {
    ($low:expr,$high:expr) => {
        (!(!0usize << (($high+1usize)-$low))) << $low
    }
}

pub(crate) use bitmask_inc;


macro_rules! bit {
    ($v:expr) => {
        1usize << $v
    }
}

pub(crate) use bit;

// File: impl_u/l2_impl.rs
pub open spec fn addr_is_zero_padded(layer: nat, addr: usize, is_page: bool) -> bool {
    is_page ==> {
        if layer == 1 {
            addr & MASK_L1_PG_ADDR == addr
        } else if layer == 2 {
            addr & MASK_L2_PG_ADDR == addr
        } else if layer == 3 {
            addr & MASK_L3_PG_ADDR == addr
        } else {
            arbitrary()
        }
    }
}

impl PDE {

    // Construct a present entry with optional global translation caching.
    pub fn new_entry(layer: usize, address: usize, is_page: bool,
        is_writable: bool, is_supervisor: bool, is_writethrough: bool,
        disable_cache: bool, disable_execute: bool, is_global: bool) -> (e: usize)
        requires
            is_global ==> is_page,
            layer <= 3,
            if is_page { 0 < layer } else { layer < 3 },
            addr_is_zero_padded(layer as nat, address, is_page),
            address & MASK_ADDR == address,
        ensures
            e & MASK_ADDR == address,
            (e & MASK_PG_FLAG_G == MASK_PG_FLAG_G) == is_global,
    {
        proof { Self::lemma_new_entry_addr_mask_is_address(layer, address, is_page,
            is_writable, is_supervisor, is_writethrough, disable_cache, disable_execute, is_global); }
        address | MASK_FLAG_P
            | if is_global { MASK_PG_FLAG_G } else { 0 }
            | if is_page && layer != 3 { MASK_L1_PG_FLAG_PS } else { 0 }
            | if is_writable { MASK_FLAG_RW } else { 0 }
            | if is_supervisor { 0 } else { MASK_FLAG_US }
            | if is_writethrough { MASK_FLAG_PWT } else { 0 }
            | if disable_cache { MASK_FLAG_PCD } else { 0 }
            | if disable_execute { MASK_FLAG_XD } else { 0 }
    }


    pub proof fn lemma_new_entry_addr_mask_is_address(
        layer: usize,
        address: usize,
        is_page: bool,
        is_writable: bool,
        is_supervisor: bool,
        is_writethrough: bool,
        disable_cache: bool,
        disable_execute: bool,
        is_global: bool,
        )
        requires
            is_global ==> is_page,
            layer <= 3,
            if is_page { 0 < layer } else { layer < 3 },
            addr_is_zero_padded(layer as nat, address, is_page),
            address & MASK_ADDR == address,
        ensures
            ({ let e = address
                | MASK_FLAG_P
                | if is_global { MASK_PG_FLAG_G } else { 0 }
                | if is_page && layer != 3 { MASK_L1_PG_FLAG_PS }  else { 0 }
                | if is_writable           { MASK_FLAG_RW }        else { 0 }
                | if is_supervisor         { 0 }                   else { MASK_FLAG_US }
                | if is_writethrough       { MASK_FLAG_PWT }       else { 0 }
                | if disable_cache         { MASK_FLAG_PCD }       else { 0 }
                | if disable_execute       { MASK_FLAG_XD }        else { 0 };
               &&& e & MASK_ADDR == address
               &&& (e & MASK_PG_FLAG_G == MASK_PG_FLAG_G) == is_global
               &&& e & MASK_FLAG_P == MASK_FLAG_P
               &&& (e & MASK_L1_PG_FLAG_PS == MASK_L1_PG_FLAG_PS) == (is_page && layer != 3)
               &&& (e & MASK_FLAG_RW == MASK_FLAG_RW) == is_writable
               &&& (e & MASK_FLAG_US == MASK_FLAG_US) == !is_supervisor
               &&& (e & MASK_FLAG_PWT == MASK_FLAG_PWT) == is_writethrough
               &&& (e & MASK_FLAG_PCD == MASK_FLAG_PCD) == disable_cache
               &&& (e & MASK_FLAG_XD == MASK_FLAG_XD) == disable_execute
               &&& (is_page && layer == 1 ==> e & MASK_PG_FLAG_PAT == 0)
               &&& (is_page && layer == 2 ==> e & MASK_PG_FLAG_PAT == 0)
               &&& e & bit!(5) == 0
               &&& e & bit!(6) == 0
            }),
    {
        axiom_max_phyaddr_width_facts();
        reveal(MASK_ADDR_SPEC);
        reveal(MASK_L1_PG_ADDR_SPEC);
        reveal(MASK_L2_PG_ADDR_SPEC);
        reveal(MASK_FLAG_P);
        reveal(MASK_FLAG_RW);
        reveal(MASK_FLAG_US);
        reveal(MASK_FLAG_PWT);
        reveal(MASK_FLAG_PCD);
        reveal(MASK_FLAG_XD);
        reveal(MASK_PG_FLAG_G);
        reveal(MASK_L1_PG_FLAG_PS);
        reveal(MASK_PG_FLAG_PAT);
        assert(1usize << 0usize == 1usize) by (bit_vector);
        assert(1usize << 1usize == 2usize) by (bit_vector);
        assert(1usize << 2usize == 4usize) by (bit_vector);
        assert(1usize << 3usize == 8usize) by (bit_vector);
        assert(1usize << 4usize == 16usize) by (bit_vector);
        assert(1usize << 5usize == 32usize) by (bit_vector);
        assert(1usize << 6usize == 64usize) by (bit_vector);
        assert(1usize << 7usize == 128usize) by (bit_vector);
        assert(1usize << 8usize == 256usize) by (bit_vector);
        assert(1usize << 12usize == 4096usize) by (bit_vector);
        assert(1usize << 63usize == 0x8000_0000_0000_0000usize) by (bit_vector);
        let w = MAX_PHYADDR_WIDTH;
        let m = MASK_ADDR;
        let m1 = MASK_L1_PG_ADDR;
        let m2 = MASK_L2_PG_ADDR;
        assert(m & 0x8000_0000_0000_0fffusize == 0) by (bit_vector)
            requires 32 <= w <= 52,
                m == (!(!0usize << ((((w - 1usize) + 1usize) - 12usize) as usize))) << 12usize;
        assert(m1 & 0x1000usize == 0) by (bit_vector)
            requires 32 <= w <= 52,
                m1 == (!(!0usize << ((((w - 1usize) + 1usize) - 30usize) as usize))) << 30usize;
        assert(m2 & 0x1000usize == 0) by (bit_vector)
            requires 32 <= w <= 52,
                m2 == (!(!0usize << ((((w - 1usize) + 1usize) - 21usize) as usize))) << 21usize;
        let e = address | 1usize
            | if is_global { 256usize } else { 0 }
            | if is_page && layer != 3 { 128usize } else { 0 }
            | if is_writable { 2usize } else { 0 }
            | if is_supervisor { 0 } else { 4usize }
            | if is_writethrough { 8usize } else { 0 }
            | if disable_cache { 16usize } else { 0 }
            | if disable_execute { 0x8000_0000_0000_0000usize } else { 0 };
        assert(
            e & m == address
            && (e & 256usize == 256usize) == is_global
            && e & 1usize == 1usize
            && (e & 128usize == 128usize) == (is_page && layer != 3)
            && (e & 2usize == 2usize) == is_writable
            && (e & 4usize == 4usize) == !is_supervisor
            && (e & 8usize == 8usize) == is_writethrough
            && (e & 16usize == 16usize) == disable_cache
            && (e & 0x8000_0000_0000_0000usize == 0x8000_0000_0000_0000usize) == disable_execute
            && (is_page && layer == 1 ==> e & 4096usize == 0)
            && (is_page && layer == 2 ==> e & 4096usize == 0)
            && e & 32usize == 0
            && e & 64usize == 0
        ) by (bit_vector)
            requires
                address & m == address,
                m & 0x8000_0000_0000_0fffusize == 0,
                m1 & 4096usize == 0,
                m2 & 4096usize == 0,
                is_page && layer == 1 ==> address & m1 == address,
                is_page && layer == 2 ==> address & m2 == address,
                e == address | 1usize
                    | if is_global { 256usize } else { 0 }
                    | if is_page && layer != 3 { 128usize } else { 0 }
                    | if is_writable { 2usize } else { 0 }
                    | if is_supervisor { 0 } else { 4usize }
                    | if is_writethrough { 8usize } else { 0 }
                    | if disable_cache { 16usize } else { 0 }
                    | if disable_execute { 0x8000_0000_0000_0000usize } else { 0 };
    }
}

}
