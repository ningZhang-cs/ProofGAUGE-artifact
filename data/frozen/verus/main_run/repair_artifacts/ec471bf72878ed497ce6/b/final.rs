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
            self@.contains(
                (addr - segment_start(segment_id)) / COMMIT_SIZE as int
            )
        )
    }
}

pub proof fn set_int_range_commit_size(sid: SegmentId, mask: &CommitMask)
    requires mask@.contains(0)
    ensures
        set_int_range(segment_start(sid), segment_start(sid) + COMMIT_SIZE) <= mask.bytes(sid),
        mask.bytes(sid).contains(segment_start(sid) + COMMIT_SIZE - 1),
{
    reveal(CommitMask::bytes);
    assert forall |addr: int| set_int_range(segment_start(sid), segment_start(sid) + COMMIT_SIZE).contains(addr)
        implies mask.bytes(sid).contains(addr) by {
        assert(0 <= addr - segment_start(sid) < COMMIT_SIZE as int);
        assert((addr - segment_start(sid)) / (COMMIT_SIZE as int) == 0);
    }
}

impl CommitMask {
    pub fn new_first(sid: Ghost<SegmentId>) -> (mask: CommitMask)
        ensures set_int_range(segment_start(sid@), segment_start(sid@) + COMMIT_SIZE) <= mask.bytes(sid@)
    {
        let mask = CommitMask { mask: [1, 0, 0, 0, 0, 0, 0, 0] };
        proof {
            reveal(is_bit_set);
            let bits = Set::new(|t: (int, usize)|
                0 <= t.0 < 8 && t.1 < 64 && is_bit_set(mask.mask[t.0], t.1));
            assert(mask.mask[0] == 1);
            assert(1usize & (1usize << 0usize) == (1usize << 0usize)) by (bit_vector);
            assert(is_bit_set(mask.mask[0], 0));
            assert(bits.contains((0, 0usize)));
            assert(bits.map(|t: (int, usize)| t.0 * 64 + t.1).contains(0));
            assert(mask@.contains(0));
            set_int_range_commit_size(sid@, &mask);
        }
        mask
    }
}

}
