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
        buffer_size > 0,
{
    logical % (2 * buffer_size as int) < buffer_size as int
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    let b = buffer_size as int;
    let period = 2 * b;
    let r = i % period;
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(b, i, period);
    assert((i + b) % period == (r + b) % period);
    assert(0 <= r < period);
    if r < b {
        vstd::arithmetic::div_mod::lemma_small_mod((r + b) as nat, period as nat);
        assert((i + b) % period == r + b);
    } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(r - b, period);
        vstd::arithmetic::div_mod::lemma_small_mod((r - b) as nat, period as nat);
        assert((i + b) % period == r - b);
    }
}


}
