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
    assert(map.insert(key, value).dom().contains(key));
    assert(map.insert(key, value)[key] == value);
    assert(exists|k: A| #[trigger] map.insert(key, value).dom().contains(k)
        && map.insert(key, value)[k] == value);
    assert forall|other: A| map.contains_key(other) && other != key implies
        map.insert(key, value).values().contains(map[other]) by {
        assert(map.insert(key, value).dom().contains(other));
        assert(map.insert(key, value)[other] == map[other]);
        assert(exists|k: A| #[trigger] map.insert(key, value).dom().contains(k)
            && map.insert(key, value)[k] == map[other]);
    }
}

}
