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
    let p = 2 * b;
    let r = i % p;
    let s = (i + b) % p;
    let q = i / p;
    let t = (i + b) / p;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, p);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i + b, p);
    vstd::arithmetic::div_mod::lemma_mod_bound(i, p);
    vstd::arithmetic::div_mod::lemma_mod_bound(i + b, p);
    assert((r < b) != (s < b)) by (nonlinear_arith)
        requires b > 0, p == 2 * b, 0 <= r < p, 0 <= s < p,
            i == p * q + r, i + b == p * t + s;

}


}
