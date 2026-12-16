use vstd::prelude::*;
use vstd::set_lib::set_int_range;

use vstd::raw_ptr::*;

fn main(){}

verus! {

/*
Definitions from vstd
-----
vstd::set_lib
-----
pub open spec fn set_int_range(lo: int, hi: int) -> Set<int>
{ 
    Set::new(|i: int| lo <= i && i < hi) 
}
-----
vstd::raw_ptr
-----
#[verifier::external_body]
pub ghost struct Provenance {}

impl Provenance {
    pub uninterp spec fn null() -> Self;
}
-----
*/

pub const INTPTR_SHIFT: u64 = 3;
pub const INTPTR_SIZE: u64 = 8;
global size_of usize == 8;

pub const SLICE_SHIFT: u64 = 13 + INTPTR_SHIFT;

pub const SLICE_SIZE: u64 = 65536; //(1 << SLICE_SHIFT);

pub const SEGMENT_SHIFT: u64 = 9 + SLICE_SHIFT;

pub const SEGMENT_SIZE: u64 = (1 << SEGMENT_SHIFT);

pub const COMMIT_SIZE: u64 = SLICE_SIZE;

pub ghost struct SegmentId {
    pub id: nat,
    pub provenance: Provenance,
    pub uniq: int,
}

pub closed spec fn segment_start(segment_id: SegmentId) -> int {
    segment_id.id * (SEGMENT_SIZE as int)
}

#[verifier::opaque]
spec fn is_bit_set(a: usize, b: usize) -> bool {
    a & (1usize << b) == (1usize << b)
}

pub struct CommitMask {
    mask: [usize; 8],     // size = COMMIT_MASK_FIELD_COUNT
}

impl CommitMask {

    pub closed spec fn view(&self) -> Set<int> {
        Set::new(|t: (int, usize)|
                 0 <= t.0 < 8 && t.1 < 64
                 && is_bit_set(self.mask[t.0], t.1)
        ).map(|t: (int, usize)| t.0 * 64 + t.1)
    }

    #[verifier::opaque]
    pub open spec fn bytes(&self, segment_id: SegmentId) -> Set<int> {
        Set::<int>::new(|addr: int|
            exists|index: int| self@.contains(index)
                && segment_start(segment_id) + index * COMMIT_SIZE <= addr
                && addr < segment_start(segment_id) + (index + 1) * COMMIT_SIZE
        )
    }
}

pub proof fn set_int_range_commit_size(sid: SegmentId, mask: CommitMask)
    requires mask@.contains(0)
    ensures set_int_range(segment_start(sid), segment_start(sid) + COMMIT_SIZE) <= mask.bytes(sid)
{
    reveal(CommitMask::bytes);
    assert forall|addr: int| set_int_range(segment_start(sid), segment_start(sid) + COMMIT_SIZE).contains(addr)
        implies mask.bytes(sid).contains(addr) by {
        assert(mask@.contains(0));
        assert(segment_start(sid) + 0 * COMMIT_SIZE <= addr);
        assert(addr < segment_start(sid) + (0 + 1) * COMMIT_SIZE);
        assert(exists|index: int| mask@.contains(index)
            && segment_start(sid) + index * COMMIT_SIZE <= addr
            && addr < segment_start(sid) + (index + 1) * COMMIT_SIZE) by {
            assert(mask@.contains(0int)
                && segment_start(sid) + 0int * COMMIT_SIZE <= addr
                && addr < segment_start(sid) + (0int + 1) * COMMIT_SIZE);
        }
    }
}

}
