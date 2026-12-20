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
    let updated = map.insert(key, value).insert(next_key, next_value);
    assert(updated.contains_key(next_key));
    assert(updated[next_key] == next_value);
    assert(exists|k: A| updated.contains_key(k) && updated[k] == next_value) by {
        assert(updated.contains_key(next_key) && updated[next_key] == next_value);
    }
    if key != next_key {
        assert(updated.contains_key(key));
        assert(updated[key] == value);
        assert(exists|k: A| updated.contains_key(k) && updated[k] == value) by {
            assert(updated.contains_key(key) && updated[key] == value);
        }
    } else if value == next_value {
        assert(updated.values().contains(value));
    }
}

}
