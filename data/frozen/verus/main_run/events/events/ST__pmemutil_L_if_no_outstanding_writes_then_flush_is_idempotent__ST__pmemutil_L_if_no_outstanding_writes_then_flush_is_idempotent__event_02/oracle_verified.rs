use vstd::prelude::*;
verus! {

pub struct PersistentMemoryByte {
    pub state_at_last_flush: u8,
    pub outstanding_write: Option<u8>,
}

impl PersistentMemoryByte {
    pub fn flush_in_place(&mut self) -> (had_write: bool)
        ensures
            *self == old(self).flush(),
            had_write == old(self).outstanding_write.is_some(),
    {
        match self.outstanding_write {
            None => false,
            Some(b) => {
                self.state_at_last_flush = b;
                self.outstanding_write = None;
                true
            },
        }
    }

    pub open spec fn flush_byte(self) -> u8 {
        match self.outstanding_write {
            None => self.state_at_last_flush,
            Some(b) => b,
        }
    }

    pub open spec fn flush(self) -> Self {
        Self { state_at_last_flush: self.flush_byte(), outstanding_write: None }
    }
}

#[verifier::ext_equal]
pub struct PersistentMemoryRegionView {
    pub state: Seq<PersistentMemoryByte>,
}

impl PersistentMemoryRegionView {
    pub open spec fn flush(self) -> Self {
        Self { state: self.state.map(|_addr, b: PersistentMemoryByte| b.flush()) }
    }

    pub open spec fn no_outstanding_writes_in_range(self, i: int, j: int) -> bool {
        forall|k| i <= k < j ==> (#[trigger] self.state[k].outstanding_write).is_none()
    }

    pub open spec fn no_outstanding_writes(self) -> bool {
        Self::no_outstanding_writes_in_range(self, 0, self.state.len() as int)
    }
}

#[verifier::ext_equal]
pub struct PersistentMemoryRegionsView {
    pub regions: Seq<PersistentMemoryRegionView>,
}

impl PersistentMemoryRegionsView {
    pub open spec fn len(self) -> nat {
        self.regions.len()
    }

    pub open spec fn spec_index(self, i: int) -> PersistentMemoryRegionView {
        self.regions[i]
    }

    pub open spec fn flush(self) -> Self {
        Self { regions: self.regions.map(|_pos, pm: PersistentMemoryRegionView| pm.flush()) }
    }

    pub open spec fn no_outstanding_writes(self) -> bool {
        forall|i: int| #![auto] 0 <= i < self.len() ==> self[i].no_outstanding_writes()
    }
}

pub trait PersistentMemoryRegion: Sized {

}

#[verifier::external_body]
pub proof fn lemma_if_no_outstanding_writes_to_region_then_flush_is_idempotent(
    region_view: PersistentMemoryRegionView,
)
    requires
        region_view.no_outstanding_writes(),
    ensures
        region_view.flush() == region_view,
{
    unimplemented!()
}

pub fn main() {
}

#[verifier::auto_ext_equal(assert, assert_by, ensures)]
pub proof fn lemma_if_no_outstanding_writes_then_flush_is_idempotent(
    regions_view: PersistentMemoryRegionsView,
)
    ensures
        regions_view.no_outstanding_writes() ==> regions_view.flush() == regions_view,
        forall|i: int, k: int| #![auto]
            0 <= i < regions_view.len() && 0 <= k < regions_view[i].state.len() ==>
            regions_view.flush()[i].state[k].state_at_last_flush == regions_view[i].state[k].flush_byte(),
{
    if regions_view.no_outstanding_writes() {
    assert forall|i: int| 0 <= i < regions_view.len() implies
        #[trigger] regions_view.flush().regions[i] == regions_view.regions[i] by {
        assert(regions_view[i].no_outstanding_writes());
        lemma_if_no_outstanding_writes_to_region_then_flush_is_idempotent(regions_view.regions[i]);
    }
    }
    assert forall|i: int, k: int| 0 <= i < regions_view.len() &&
        0 <= k < regions_view[i].state.len() implies
        #[trigger] regions_view.flush()[i].state[k].state_at_last_flush == regions_view[i].state[k].flush_byte() by {
    }
}

} // verus!
