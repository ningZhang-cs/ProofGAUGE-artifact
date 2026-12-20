use vstd::prelude::*;

fn main() {}
pub type LogicalLogIdx = int;
pub type LogIdx = nat;

verus!{

// File: constants.rs
pub open const LOG_SIZE: usize = 512 * 1024;

// File: spec/cyclicbuffer.rs
/// converts the logical to the physical log index
pub open spec fn log_entry_idx(logical: LogicalLogIdx, buffer_size: nat) -> LogIdx
    recommends
        buffer_size == LOG_SIZE,
{
    (logical % (buffer_size as int)) as nat
}

/// predicate to check whether a log entry is alive
pub open spec fn log_entry_is_alive(
    alive_bits: Map<LogIdx, bool>,
    logical: LogicalLogIdx,
    buffer_size: nat,
) -> bool
    recommends
        buffer_size == LOG_SIZE,
{
    let phys_id = log_entry_idx(logical, buffer_size);
    alive_bits[phys_id as nat] == log_entry_alive_value(logical, buffer_size)
}

/// the value the alive but must have for the entry to be alive, this flips on wrap around
pub open spec fn log_entry_alive_value(logical: LogicalLogIdx, buffer_size: nat) -> bool
    recommends
        buffer_size == LOG_SIZE,
{
    ((logical / buffer_size as int) % 2) == 0
}

spec fn add_buffersize(i: int, buffer_size: nat) -> int {
    i + buffer_size
}

proof fn log_entry_alive_wrap_around_helper(
    alive_bits: Map<LogIdx, bool>,
    buffer_size: nat,
    low: nat,
    high: nat,
)
    requires
        buffer_size == LOG_SIZE,
        forall|i: nat| i < buffer_size <==> alive_bits.contains_key(i),
        low <= high <= low + buffer_size,
        high + buffer_size <= usize::MAX,
        forall|i: int|
            low <= i <= high ==> !#[trigger] log_entry_is_alive( alive_bits, add_buffersize(i, buffer_size), buffer_size),
    ensures
        forall|i: int|
            low + buffer_size <= i <= high + buffer_size ==> !#[trigger] log_entry_is_alive( alive_bits, i, buffer_size),
{
    assert forall|i: int| low + buffer_size <= i <= high + buffer_size
        implies !#[trigger] log_entry_is_alive(alive_bits, i, buffer_size) by {
        let j = i - buffer_size as int;
        assert(low <= j <= high);
        assert(add_buffersize(j, buffer_size) == i);
        assert(!log_entry_is_alive(alive_bits, add_buffersize(j, buffer_size), buffer_size));
    }
}


/// Advance a machine-sized log window by one buffer capacity.
fn advance_dead_window(alive_bits: Ghost<Map<LogIdx, bool>>, low: usize, high: usize) -> (window: (usize, usize))
    requires
        low <= high <= low + LOG_SIZE,
        high <= usize::MAX - LOG_SIZE,
        forall|i: nat| i < LOG_SIZE <==> alive_bits@.contains_key(i),
        forall|i: int| low <= i <= high ==>
            !#[trigger] log_entry_is_alive(alive_bits@, add_buffersize(i, LOG_SIZE as nat), LOG_SIZE as nat),
    ensures
        window.0 == low + LOG_SIZE,
        window.1 == high + LOG_SIZE,
        forall|i: int| window.0 <= i <= window.1 ==>
            !#[trigger] log_entry_is_alive(alive_bits@, i, LOG_SIZE as nat),
{
    proof {
        log_entry_alive_wrap_around_helper(alive_bits@, LOG_SIZE as nat, low as nat, high as nat);
    }
    (low + LOG_SIZE, high + LOG_SIZE)
}

}
