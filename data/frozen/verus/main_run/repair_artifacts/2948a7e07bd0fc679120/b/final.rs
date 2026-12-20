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
    assert(map.insert(key, value).dom().contains(key));
    assert(map.insert(key, value)[key] == value);
    assert(exists|k: A| #[trigger] map.insert(key, value).dom().contains(k)
        && map.insert(key, value)[k] == value);
    let updated = map.insert(key, value).insert(next_key, next_value);
    assert(updated.dom().contains(next_key));
    assert(updated[next_key] == next_value);
    assert(exists|k: A| #[trigger] updated.dom().contains(k)
        && updated[k] == next_value);
    if key != next_key {
        assert(updated.dom().contains(key));
        assert(updated[key] == value);
        assert(exists|k: A| #[trigger] updated.dom().contains(k)
            && updated[k] == value);
    }
}

}
