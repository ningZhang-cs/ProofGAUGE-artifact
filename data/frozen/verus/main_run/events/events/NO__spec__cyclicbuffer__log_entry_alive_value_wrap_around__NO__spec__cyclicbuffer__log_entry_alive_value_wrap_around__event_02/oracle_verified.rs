use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

fn main() {}

pub type NodeId = nat;
pub type LogicalLogIdx = int;

verus!{

// File: constants.rs
pub open const LOG_SIZE: usize = 512 * 1024;

// File: spec/cyclicbuffer.rs
/// the value the alive but must have for the entry to be alive, this flips on wrap around
pub open spec fn log_entry_alive_value(logical: LogicalLogIdx, buffer_size: nat) -> bool
    recommends
        buffer_size == LOG_SIZE,
{
    ((logical / buffer_size as int) % 2) == 0
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
        (i + buffer_size as int) / (buffer_size as int) == i / (buffer_size as int) + 1,
{    assert((i + buffer_size as int) / (buffer_size as int) == i / (buffer_size as int) + 1) by (nonlinear_arith)
        requires buffer_size > 0;
    lemma_mod_adds(i / (buffer_size as int), 1, 2);
}

/// Advance a logical index by one full ring and update its alive bit.
pub fn advance_ring(i: u64, buffer_size: u64, alive: bool) -> (result: (u64, bool))
    requires
        buffer_size > 0,
        i <= u64::MAX - buffer_size,
        alive == log_entry_alive_value(i as int, buffer_size as nat),
    ensures
        result.0 as int == i as int + buffer_size as int,
        result.1 == log_entry_alive_value(result.0 as int, buffer_size as nat),
{
    proof { log_entry_alive_value_wrap_around(i as int, buffer_size as nat); }
    (i + buffer_size, !alive)
}

}
