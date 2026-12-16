use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/os_invariant.rs
pub open spec fn normalized_insert_value(value: u64) -> u64 {
    if value == 0 { 1 } else { value }
}

pub fn normalize_insert_value(value: u64) -> (result: u64)
    ensures result == normalized_insert_value(value),
{
    if value == 0 { 1 } else { value }
}

pub proof fn lemma_map_insert_value<A>(map: Map<A, u64>, key: A, value: u64)
    ensures
        map.insert(key, normalized_insert_value(value)).values().contains(normalized_insert_value(value)),
        normalized_insert_value(value) != 0,
{
    let normalized = normalized_insert_value(value);
    let updated = map.insert(key, normalized);
    assert(updated.contains_key(key));
    assert(updated[key] == normalized);
    assert(exists|k: A| updated.contains_key(k) && updated[k] == normalized) by {
        assert(updated.contains_key(key) && updated[key] == normalized);
    }
}

}
