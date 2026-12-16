use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/os_invariant.rs
pub proof fn lemma_map_insert_value<A, B>(
    map: Map<A, B>, key: A, value: B, next_key: A, next_value: B,
)
    ensures
        map.insert(key, value).insert(next_key, next_value).values().contains(next_value),
        (key != next_key || value == next_value) ==>
            map.insert(key, value).insert(next_key, next_value).values().contains(value),
{
    let updated = map.insert(key, value);
    assert(updated.dom().contains(key));
    assert(updated[key] == value);
    assert(updated.contains_value(value));
    let final_map = updated.insert(next_key, next_value);
    assert(final_map.dom().contains(next_key));
    assert(final_map[next_key] == next_value);
    assert(final_map.contains_value(next_value));
    if key != next_key {
        assert(final_map.dom().contains(key));
        assert(final_map[key] == value);
        assert(final_map.contains_value(value));
    }
}

}
