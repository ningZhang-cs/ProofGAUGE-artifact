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
    proof {
        assert((1u64 << 7u64) == 128u64) by (bit_vector);
        assert((1u64 << 1u64) == 2u64) by (bit_vector);
        assert((1u64 << 2u64) == 4u64) by (bit_vector);
        assert((1u64 << 63u64) == 0x8000_0000_0000_0000u64) by (bit_vector);
        assert(PAGE_ENTRY_PS_MASK == 128u64);
        assert(PAGE_ENTRY_WRITE_MASK == 2u64);
        assert(PAGE_ENTRY_USER_MASK == 4u64);
        assert(PAGE_ENTRY_EXECUTE_MASK == 0x8000_0000_0000_0000u64);
    }
    let mut ret: usize = page_entry.addr;
    let ghost r0 = ret;

    if page_entry.perm.present == true {

        ret = ret | 0x21u64 as usize;

    }

    proof { assert(ret == if page_entry.perm.present { r0 | 0x21usize } else { r0 }); }
    let ghost r1 = ret;

    if page_entry.perm.ps == true {
        ret = ret | (0x1u64 << 0x7u64) as usize;
    }
    proof { assert(ret == if page_entry.perm.ps { r1 | 128usize } else { r1 }); }
    let ghost r2 = ret;

    if page_entry.perm.write == true {
        ret = ret | (0x1u64 << 0x1u64) as usize;
    }
    proof { assert(ret == if page_entry.perm.write { r2 | 2usize } else { r2 }); }
    let ghost r3 = ret;

    if page_entry.perm.execute_disable == true {
        ret = ret | (0x1u64 << 63u64) as usize;
    }
    proof { assert(ret == if page_entry.perm.execute_disable { r3 | 0x8000_0000_0000_0000usize } else { r3 }); }
    let ghost r4 = ret;

    if page_entry.perm.user == true {
        ret = ret | (0x1u64 << 2u64) as usize;
    }

    proof {
        assert(ret == if page_entry.perm.user { r4 | 4usize } else { r4 });
        let addr = page_entry.addr;
        let present = page_entry.perm.present;
        let ps = page_entry.perm.ps;
        let write = page_entry.perm.write;
        let execute_disable = page_entry.perm.execute_disable;
        let user = page_entry.perm.user;
        assert((ret & 1usize != 0) == present
            && (ret & 0x20usize != 0) == present
            && (ret & 128usize != 0) == ps
            && (ret & 2usize != 0) == write
            && (ret & 0x8000_0000_0000_0000usize != 0) == execute_disable
            && (ret & 4usize != 0) == user
            && (ret & 0x0000_ffff_ffff_f000usize) == addr) by (bit_vector)
            requires
                addr & !0x0000_ffff_ffff_f000usize == 0,
                r0 == addr,
                r1 == if present { r0 | 0x21usize } else { r0 },
                r2 == if ps { r1 | 128usize } else { r1 },
                r3 == if write { r2 | 2usize } else { r2 },
                r4 == if execute_disable { r3 | 0x8000_0000_0000_0000usize } else { r3 },
                ret == if user { r4 | 4usize } else { r4 },
        { }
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
