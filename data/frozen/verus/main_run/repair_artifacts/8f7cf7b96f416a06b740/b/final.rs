use vstd::prelude::*;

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
        log_entry_alive_value(i, buffer_size) == log_entry_alive_value(i + 2 * (buffer_size as int), buffer_size),
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i - (buffer_size as int), buffer_size),
{
    vstd::arithmetic::div_mod::lemma_div_plus_one(i, buffer_size as int);
    vstd::arithmetic::div_mod::lemma_div_plus_one(i + buffer_size as int, buffer_size as int);
    vstd::arithmetic::div_mod::lemma_div_plus_one(i - buffer_size as int, buffer_size as int);
    let q = i / (buffer_size as int);
    assert((q + 1) % 2 != q % 2) by {
        assert(0 <= q % 2 < 2);
        assert(0 <= (q + 1) % 2 < 2);
    }
    assert((q + 2) % 2 != (q + 1) % 2) by {
        assert(0 <= (q + 1) % 2 < 2);
        assert(0 <= (q + 2) % 2 < 2);
    }
    assert(q % 2 != (q - 1) % 2) by {
        assert(0 <= q % 2 < 2);
        assert(0 <= (q - 1) % 2 < 2);
    }
}


}
