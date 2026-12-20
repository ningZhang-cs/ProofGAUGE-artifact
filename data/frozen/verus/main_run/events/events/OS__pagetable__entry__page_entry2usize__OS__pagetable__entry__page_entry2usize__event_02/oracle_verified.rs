use vstd::prelude::*;
use vstd::simple_pptr::*;

fn main() {}

verus!{

global size_of usize==8;

pub type PAddr = usize;

// File: pagetable/entry.rs
#[derive(Clone,Debug)]
pub struct PageEntryPerm {
    pub present: bool,
    pub ps: bool,
    pub write: bool,
    pub execute_disable: bool,
    pub user: bool,
}

#[derive(Clone,Debug)]
pub struct PageEntry {
    pub addr: PAddr,
    pub perm: PageEntryPerm,
    // pub ps: bool,
}

pub open spec fn usize2present(v: usize) -> bool {
    (v & PAGE_ENTRY_PRESENT_MASK as usize) != 0
}

pub open spec fn usize2accessed(v: usize) -> bool {
    (v & PAGE_ENTRY_ACCESSED_MASK as usize) != 0
}

pub open spec fn usize2ps(v: usize) -> bool {
    (v & PAGE_ENTRY_PS_MASK as usize) != 0
}

pub open spec fn usize2write(v: usize) -> bool {
    (v & PAGE_ENTRY_WRITE_MASK as usize) != 0
}

pub open spec fn usize2execute_disable(v: usize) -> bool {
    (v & PAGE_ENTRY_EXECUTE_MASK as usize) != 0
}

pub open spec fn usize2user(v: usize) -> bool {
    (v & PAGE_ENTRY_USER_MASK as usize) != 0
}

pub open spec fn spec_usize2page_entry_perm(v: usize) -> PageEntryPerm {
    PageEntryPerm {
        present: usize2present(v),
        ps: usize2ps(v),
        write: usize2write(v),
        execute_disable: usize2execute_disable(v),
        user: usize2user(v),
    }
}

#[verifier::external_body]
#[verifier(when_used_as_spec(spec_usize2page_entry_perm))]
pub fn usize2page_entry_perm(v: usize) -> (ret: PageEntryPerm)
    ensures
        ret =~= spec_usize2page_entry_perm(v),
        v == 0 ==> ret.present == false && ret.ps == false && ret.write == false
            && ret.execute_disable == false && ret.user == false,
{
    unimplemented!()
}

pub open spec fn spec_usize2pa(v: usize) -> PAddr {
    v & MEM_MASK as usize
}

proof fn encoding_lemma(addr: usize, p: bool, ps: bool, w: bool, x: bool, u: bool, r: usize)
    requires addr & (!0x0000_ffff_ffff_f000u64) as usize == 0, r == addr | (if p { 33usize } else { 0usize }) | (if ps { 128usize } else { 0usize }) | (if w { 2usize } else { 0usize }) | (if x { 0x8000_0000_0000_0000usize } else { 0usize }) | (if u { 4usize } else { 0usize })
    ensures (r & 1usize != 0) == p, (r & 32usize != 0) == p, (r & 128usize != 0) == ps,
        (r & 2usize != 0) == w, (r & 0x8000_0000_0000_0000usize != 0) == x,
        (r & 4usize != 0) == u, r & 0x0000_ffff_ffff_f000usize == addr,
        r & 0x7fff_0000_0000_0f58usize == 0,
{ assert((r & 1usize != 0) == p && (r & 32usize != 0) == p && (r & 128usize != 0) == ps && (r & 2usize != 0) == w && (r & 0x8000_0000_0000_0000usize != 0) == x && (r & 4usize != 0) == u && r & 0x0000_ffff_ffff_f000usize == addr && r & 0x7fff_0000_0000_0f58usize == 0) by (bit_vector) requires addr & (!0x0000_ffff_ffff_f000u64) as usize == 0, r == addr | (if p { 33usize } else { 0usize }) | (if ps { 128usize } else { 0usize }) | (if w { 2usize } else { 0usize }) | (if x { 0x8000_0000_0000_0000usize } else { 0usize }) | (if u { 4usize } else { 0usize }); }

pub fn page_entry2usize(page_entry: &PageEntry) -> (ret: usize)
    requires
        MEM_valid(page_entry.addr),
    ensures
        usize2present(ret) == page_entry.perm.present,
        usize2accessed(ret) == page_entry.perm.present,
        usize2ps(ret) == page_entry.perm.ps,
        usize2write(ret) == page_entry.perm.write,
        usize2execute_disable(ret) == page_entry.perm.execute_disable,
        usize2user(ret) == page_entry.perm.user,
        usize2pa(ret) == page_entry.addr,
        usize2page_entry_perm(ret) =~= page_entry.perm,
{
    let mut ret: usize = page_entry.addr;

    proof { assert(ret | 0usize == ret) by (bit_vector); }

    if page_entry.perm.present == true {

        ret = ret | 0x21u64 as usize;

    }

    proof { assert(ret | 0usize == ret) by (bit_vector); }

    if page_entry.perm.ps == true {
        ret = ret | (0x1u64 << 0x7u64) as usize;
    }

    proof { assert(ret | 0usize == ret) by (bit_vector); }

    if page_entry.perm.write == true {
        ret = ret | (0x1u64 << 0x1u64) as usize;
    }

    proof { assert(ret | 0usize == ret) by (bit_vector); }

    if page_entry.perm.execute_disable == true {
        ret = ret | (0x1u64 << 63u64) as usize;
    }

    proof { assert(ret | 0usize == ret) by (bit_vector); }

    if page_entry.perm.user == true {
        ret = ret | (0x1u64 << 2u64) as usize;
    }

    proof {
        assert(MEM_MASK == 0x0000_ffff_ffff_f000u64) by (compute);
        assert(PAGE_ENTRY_PRESENT_MASK == 1u64) by (compute);
        assert(PAGE_ENTRY_PS_MASK == 128u64) by (compute);
        assert(PAGE_ENTRY_WRITE_MASK == 2u64) by (compute);
        assert(PAGE_ENTRY_USER_MASK == 4u64) by (compute);
        assert(PAGE_ENTRY_EXECUTE_MASK == 0x8000_0000_0000_0000u64) by (compute);
        assert((0x1u64 << 0x7u64) as usize == 128usize) by (compute);
        assert((0x1u64 << 0x1u64) as usize == 2usize) by (compute);
        assert((0x1u64 << 63u64) as usize == 0x8000_0000_0000_0000usize) by (compute);
        assert((0x1u64 << 2u64) as usize == 4usize) by (compute);
        assert(PAGE_ENTRY_ACCESSED_MASK == 32u64) by (compute);
        assert(0x21u64 as usize == 33usize) by (compute);
        encoding_lemma(page_entry.addr, page_entry.perm.present, page_entry.perm.ps, page_entry.perm.write, page_entry.perm.execute_disable, page_entry.perm.user, ret);
    }
    return ret;
}

#[verifier::external_body]
#[verifier(when_used_as_spec(spec_usize2pa))]
pub fn usize2pa(v: usize) -> (ret: PAddr)
    ensures
        ret =~= spec_usize2pa(v),
        MEM_valid(ret),
{
    unimplemented!()
}



// File: util/page_ptr_util_u.rs
pub open spec fn MEM_valid(v: PAddr) -> bool {
    v & (!MEM_MASK) as usize == 0
}


// File: define.rs
pub const MEM_MASK: u64 = 0x0000_ffff_ffff_f000;

pub const PAGE_ENTRY_WRITE_SHIFT: u64 = 1;

pub const PAGE_ENTRY_USER_SHIFT: u64 = 2;

pub const PAGE_ENTRY_PS_SHIFT: u64 = 7;

pub const PAGE_ENTRY_EXECUTE_SHIFT: u64 = 63;

pub const PAGE_ENTRY_ACCESSED_MASK: u64 = 0x20;

pub const PAGE_ENTRY_PRESENT_MASK: u64 = 0x1;

pub const PAGE_ENTRY_WRITE_MASK: u64 = 0x1u64 << PAGE_ENTRY_WRITE_SHIFT;

pub const PAGE_ENTRY_USER_MASK: u64 = 0x1u64 << PAGE_ENTRY_USER_SHIFT;

pub const PAGE_ENTRY_PS_MASK: u64 = 0x1u64 << PAGE_ENTRY_PS_SHIFT;

pub const PAGE_ENTRY_EXECUTE_MASK: u64 = 0x1u64 << PAGE_ENTRY_EXECUTE_SHIFT;


}
