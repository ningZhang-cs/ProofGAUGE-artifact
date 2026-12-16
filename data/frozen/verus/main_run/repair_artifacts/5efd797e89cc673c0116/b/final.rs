use vstd::prelude::*;

verus! {

pub struct AbstractLogState {
    pub head: int,
    pub log: Seq<u8>,
    pub pending: Seq<u8>,
    pub capacity: int,
}

impl AbstractLogState {
    pub open spec fn tentatively_append(self, bytes: Seq<u8>) -> Self {
        Self { pending: self.pending + bytes, ..self }
    }
}

pub struct LogInfo {
    pub log_area_len: u64,
    pub head: u128,
    pub head_log_area_offset: u64,
    pub log_length: u64,
    pub log_plus_pending_length: u64,
}

impl LogInfo {
    pub open spec fn tentatively_append(self, num_bytes: u64) -> Self {
        Self { log_plus_pending_length: (self.log_plus_pending_length + num_bytes) as u64, ..self }
    }
}

pub const MIN_LOG_AREA_SIZE: u64 = 1;

pub open spec fn relative_log_pos_to_log_area_offset(
    pos_relative_to_head: int,
    head_log_area_offset: int,
    log_area_len: int,
) -> int {
    let log_area_offset = head_log_area_offset + pos_relative_to_head;
    if log_area_offset >= log_area_len {
        log_area_offset - log_area_len
    } else {
        log_area_offset
    }
}

pub open spec fn log_area_offset_to_relative_log_pos(
    log_area_offset: int,
    head_log_area_offset: int,
    log_area_len: int,
) -> int {
    if log_area_offset >= head_log_area_offset {
        log_area_offset - head_log_area_offset
    } else {
        log_area_offset - head_log_area_offset + log_area_len
    }
}

pub open spec fn info_consistent_with_log_area(
    log_area_view: PersistentMemoryRegionView,
    info: LogInfo,
    state: AbstractLogState,
) -> bool {
    &&& info.log_area_len >= MIN_LOG_AREA_SIZE
    &&& info.log_length <= info.log_plus_pending_length <= info.log_area_len
    &&& info.head_log_area_offset == info.head as int % info.log_area_len as int
    &&& info.head + info.log_plus_pending_length <= u128::MAX
    &&& state.log.len() == info.log_length
    &&& state.pending.len() == info.log_plus_pending_length - info.log_length
    &&& state.head == info.head
    &&& state.capacity == info.log_area_len
    &&& forall|pos_relative_to_head: int|
        {
            let log_area_offset = #[trigger] relative_log_pos_to_log_area_offset(
                pos_relative_to_head,
                info.head_log_area_offset as int,
                info.log_area_len as int,
            );
            let pmb = log_area_view.state[log_area_offset];
            &&& 0 <= pos_relative_to_head < info.log_length ==> {
                &&& pmb.state_at_last_flush == state.log[pos_relative_to_head]
                &&& pmb.outstanding_write.is_none()
            }
            &&& info.log_length <= pos_relative_to_head < info.log_plus_pending_length
                ==> pmb.flush_byte() == state.pending[pos_relative_to_head - info.log_length]
            &&& info.log_plus_pending_length <= pos_relative_to_head < info.log_area_len
                ==> pmb.outstanding_write.is_none()
        }
}

pub open spec fn log_area_offset_unreachable_during_recovery(
    head_log_area_offset: int,
    log_area_len: int,
    log_length: int,
    log_area_offset: int,
) -> bool {
    log_area_offset_to_relative_log_pos(log_area_offset, head_log_area_offset, log_area_len)
        >= log_length
}

pub struct PersistentMemoryByte {
    pub state_at_last_flush: u8,
    pub outstanding_write: Option<u8>,
}

impl PersistentMemoryByte {
    pub open spec fn write(self, byte: u8) -> Self {
        Self { state_at_last_flush: self.state_at_last_flush, outstanding_write: Some(byte) }
    }

    pub open spec fn flush_byte(self) -> u8 {
        match self.outstanding_write {
            None => self.state_at_last_flush,
            Some(b) => b,
        }
    }
}

pub struct PersistentMemoryRegionView {
    pub state: Seq<PersistentMemoryByte>,
}

impl PersistentMemoryRegionView {
    pub open spec fn len(self) -> nat {
        self.state.len()
    }

    pub open spec fn write(self, addr: int, bytes: Seq<u8>) -> Self {
        Self {
            state: self.state.map(
                |pos: int, pre_byte: PersistentMemoryByte|
                    if addr <= pos < addr + bytes.len() {
                        pre_byte.write(bytes[pos - addr])
                    } else {
                        pre_byte
                    },
            ),
        }
    }

    pub open spec fn no_outstanding_writes_in_range(self, i: int, j: int) -> bool {
        forall|k| i <= k < j ==> (#[trigger] self.state[k].outstanding_write).is_none()
    }
}

// A circular write is represented as one region transformation, rather than
// as a pair of sequential transformations at the end and start of the area.
pub open spec fn write_wrapping(view: PersistentMemoryRegionView, addr: int, bytes: Seq<u8>) -> PersistentMemoryRegionView {
    let first = view.len() as int - addr;
    PersistentMemoryRegionView { state: Seq::new(view.len(), |i: int| {
        if addr <= i < view.len() {
            view.state[i].write(bytes[i - addr])
        } else if 0 <= i < bytes.len() - first {
            view.state[i].write(bytes[first + i])
        } else {
            view.state[i]
        }
    }) }
}

#[verifier::external_body]
pub proof fn lemma_tentatively_append(
    pm_region_view: PersistentMemoryRegionView,
    bytes_to_append: Seq<u8>,
    prev_info: LogInfo,
    prev_state: AbstractLogState,
)
    requires
        pm_region_view.len() == prev_info.log_area_len,
        info_consistent_with_log_area(pm_region_view, prev_info, prev_state),
        ({
            let log_area_len = prev_info.log_area_len;
            let num_bytes = bytes_to_append.len();
            let max_len_without_wrapping = log_area_len - relative_log_pos_to_log_area_offset(
                prev_info.log_plus_pending_length as int,
                prev_info.head_log_area_offset as int,
                log_area_len as int,
            );
            &&& 0 < num_bytes <= max_len_without_wrapping
            &&& prev_info.log_plus_pending_length + num_bytes <= log_area_len
            &&& prev_info.head + prev_info.log_plus_pending_length + num_bytes <= u128::MAX
        }),
    ensures
        ({
            let log_area_len = prev_info.log_area_len;
            let num_bytes = bytes_to_append.len();
            let new_info = prev_info.tentatively_append(num_bytes as u64);
            let new_state = prev_state.tentatively_append(bytes_to_append);
            let write_addr = relative_log_pos_to_log_area_offset(
                prev_info.log_plus_pending_length as int,
                prev_info.head_log_area_offset as int,
                log_area_len as int,
            );
            let pm_region_view2 = pm_region_view.write(write_addr, bytes_to_append);
            &&& pm_region_view.no_outstanding_writes_in_range(write_addr, write_addr + num_bytes)
            &&& forall|log_area_offset: int|
                write_addr <= log_area_offset < write_addr + num_bytes
                    ==> log_area_offset_unreachable_during_recovery(
                    prev_info.head_log_area_offset as int,
                    prev_info.log_area_len as int,
                    prev_info.log_length as int,
                    log_area_offset,
                )
            &&& info_consistent_with_log_area(pm_region_view2, new_info, new_state)
        }),
{
    unimplemented!()
}

fn main() {
}

#[verifier::auto_ext_equal(assert, assert_by, ensures)]
pub proof fn lemma_tentatively_append_wrapping(
    pm_region_view: PersistentMemoryRegionView,
    bytes_to_append: Seq<u8>,
    prev_info: LogInfo,
    prev_state: AbstractLogState,
)
    requires
        pm_region_view.len() == prev_info.log_area_len,
        info_consistent_with_log_area(pm_region_view, prev_info, prev_state),
        ({
            let log_area_len = prev_info.log_area_len;
            let num_bytes = bytes_to_append.len();
            let max_len_without_wrapping = log_area_len - relative_log_pos_to_log_area_offset(
                prev_info.log_plus_pending_length as int,
                prev_info.head_log_area_offset as int,
                log_area_len as int,
            );
            &&& num_bytes > max_len_without_wrapping
            &&& prev_info.head + prev_info.log_plus_pending_length + num_bytes <= u128::MAX
            &&& num_bytes <= log_area_len - prev_info.log_plus_pending_length
        }),
    ensures
        ({
            let log_area_len = prev_info.log_area_len;
            let max_len_without_wrapping = log_area_len - relative_log_pos_to_log_area_offset(
                prev_info.log_plus_pending_length as int,
                prev_info.head_log_area_offset as int,
                log_area_len as int,
            );
            let new_info = prev_info.tentatively_append(bytes_to_append.len() as u64);
            let new_state = prev_state.tentatively_append(bytes_to_append);
            let bytes_to_append_part1 = bytes_to_append.subrange(
                0,
                max_len_without_wrapping as int,
            );
            let bytes_to_append_part2 = bytes_to_append.subrange(
                max_len_without_wrapping as int,
                bytes_to_append.len() as int,
            );
            let write_addr = relative_log_pos_to_log_area_offset(
                prev_info.log_plus_pending_length as int,
                prev_info.head_log_area_offset as int,
                log_area_len as int,
            );
            let pm_region_view2 = pm_region_view.write(write_addr, bytes_to_append_part1);
            let pm_region_view3 = pm_region_view2.write(0int, bytes_to_append_part2);
            &&& pm_region_view.no_outstanding_writes_in_range(
                write_addr,
                write_addr + bytes_to_append_part1.len(),
            )
            &&& forall|log_area_offset: int|
                write_addr <= log_area_offset < write_addr + bytes_to_append_part1.len()
                    ==> log_area_offset_unreachable_during_recovery(
                    prev_info.head_log_area_offset as int,
                    prev_info.log_area_len as int,
                    prev_info.log_length as int,
                    log_area_offset,
                )
            &&& pm_region_view2.no_outstanding_writes_in_range(
                0int,
                bytes_to_append_part2.len() as int,
            )
            &&& forall|log_area_offset: int|
                0 <= log_area_offset < bytes_to_append_part2.len()
                    ==> log_area_offset_unreachable_during_recovery(
                    prev_info.head_log_area_offset as int,
                    prev_info.log_area_len as int,
                    prev_info.log_length as int,
                    log_area_offset,
                )
            &&& pm_region_view3 == write_wrapping(pm_region_view, write_addr, bytes_to_append)
            &&& info_consistent_with_log_area(write_wrapping(pm_region_view, write_addr, bytes_to_append), new_info, new_state)
        }),
{
    let len = prev_info.log_area_len as int;
    let head = prev_info.head_log_area_offset as int;
    let used = prev_info.log_plus_pending_length as int;
    let addr = relative_log_pos_to_log_area_offset(used, head, len);
    let n = bytes_to_append.len() as int;
    let first_len = len - addr;
    let part1 = bytes_to_append.subrange(0, first_len);
    let part2 = bytes_to_append.subrange(first_len, n);

    assert(0 <= head < len) by {
        vstd::arithmetic::div_mod::lemma_mod_bound(prev_info.head as int, len);
    }
    assert(0 <= used <= len);
    assert(0 <= addr < len || addr == len);
    assert(0 <= first_len < n);
    assert(first_len > 0) by {
        if addr == len {
            assert(head + used == 2 * len);
            assert(head < len);
        }
    }
    assert(part1.len() == first_len);
    assert(part2.len() == n - first_len);
    lemma_tentatively_append(pm_region_view, part1, prev_info, prev_state);

    let info1 = prev_info.tentatively_append(part1.len() as u64);
    let state1 = prev_state.tentatively_append(part1);
    let pm1 = pm_region_view.write(addr, part1);
    assert(info1.log_plus_pending_length as int == used + first_len);
    assert(relative_log_pos_to_log_area_offset(used + first_len, head, len) == 0);
    assert(pm1.len() == len);
    lemma_tentatively_append(pm1, part2, info1, state1);
    let pm2 = pm1.write(0int, part2);
    let circular = write_wrapping(pm_region_view, addr, bytes_to_append);
    assert(pm2.state =~= circular.state) by {
        assert forall|i: int| 0 <= i < len implies pm2.state[i] == circular.state[i] by {
            if i < part2.len() {
                assert(i < addr);
                assert(part2[i] == bytes_to_append[first_len + i]);
            } else if addr <= i {
                assert(part1[i - addr] == bytes_to_append[i - addr]);
            }
        }
    }
    assert(pm2 == circular);
    assert(part1 + part2 =~= bytes_to_append);
    assert((prev_state.pending + part1) + part2 =~= prev_state.pending + bytes_to_append);
    assert(state1.tentatively_append(part2) == prev_state.tentatively_append(bytes_to_append));
    assert(info1.tentatively_append(part2.len() as u64) == prev_info.tentatively_append(bytes_to_append.len() as u64));
}

} // verus!
