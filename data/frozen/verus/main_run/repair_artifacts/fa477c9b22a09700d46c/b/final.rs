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
    assert(map.insert(key, normalized).dom().contains(key));
    assert(map.insert(key, normalized)[key] == normalized);
    assert(exists|k: A| #[trigger] map.insert(key, normalized).dom().contains(k)
        && map.insert(key, normalized)[k] == normalized);
}


}
