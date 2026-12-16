use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/os_invariant.rs
pub open spec fn maps_value_at<A, B>(map: Map<A, B>, key: A, value: B) -> bool {
    map.contains_key(key) && map[key] == value
}

pub open spec fn has_mapped_value<A, B>(map: Map<A, B>, value: B) -> bool {
    exists|key: A| maps_value_at(map, key, value)
}

pub proof fn lemma_map_insert_value<A, B>(map: Map<A, B>, key: A, value: B)
    ensures
        maps_value_at(map.insert(key, value), key, value),
        has_mapped_value(map.insert(key, value), value),
        map.insert(key, value).values().contains(value),
{
    assert(map.insert(key, value).dom().contains(key));
    assert(map.insert(key, value)[key] == value);
    assert(maps_value_at(map.insert(key, value), key, value));
    assert(exists|k: A| maps_value_at(map.insert(key, value), k, value));
    assert(exists|k: A| #[trigger] map.insert(key, value).dom().contains(k)
        && map.insert(key, value)[k] == value);
}

}
