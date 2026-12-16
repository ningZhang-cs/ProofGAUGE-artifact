use vstd::prelude::*;

fn main() {}

verus!{

// File: spec_t/os_invariant.rs
pub proof fn lemma_map_insert_value<A, B>(map: Map<A, B>, key: A, value: B)
    ensures
        map.insert(key, value).values().contains(value),
        forall|other: A| map.contains_key(other) && other != key ==>
            map.insert(key, value).values().contains(map[other]),
{
    let updated = map.insert(key, value);
    assert(updated.dom().contains(key));
    assert(updated[key] == value);
    assert(updated.contains_value(value));
}

}
