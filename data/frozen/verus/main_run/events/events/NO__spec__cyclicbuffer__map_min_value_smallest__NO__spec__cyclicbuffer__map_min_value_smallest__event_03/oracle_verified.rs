use vstd::prelude::*;
fn main() {}
pub type NodeId = nat;
verus! {

// File: spec/utils.rs
pub open spec fn map_contains_value<K, V>(
    map: Map<K, V>,
    val: V,
) -> bool
{
    exists|i: K| #[trigger] map.contains_key(i) && map.index(i) == val
}


pub open spec fn map_min_value(m: Map<NodeId, nat>, len: nat) -> Option<nat>
    decreases len,
{
    if len == 0 { None } else if len == 1 { Some(m.index(0)) } else {
        Some(min(map_min_value(m, (len - 1) as nat).unwrap(), m.index((len - 1) as nat)))
    }
}
pub open spec fn min(x: nat, y: nat) -> nat { if x < y { x } else { y } }
proof fn map_min_value_smallest(m: Map<NodeId, nat>, len: nat)
    requires forall|i: nat| i < len ==> m.contains_key(i),
    ensures
        len == 0 ==> map_min_value(m, len).is_none(),
        len > 0 ==> map_min_value(m, len).is_some(),
        len > 0 ==> map_contains_value(m, map_min_value(m, len).unwrap()),
        len > 0 ==> forall|i: nat| i < len ==> map_min_value(m, len).unwrap() <= m.index(i),
        len > 0 ==> exists|i: nat| i < len && m.contains_key(i) && m.index(i) == map_min_value(m, len).unwrap(),
    decreases len,
{
    if len == 0 {
    } else if len == 1 {
        assert(m.contains_key(0));
    } else {
        let prev = (len - 1) as nat;
        map_min_value_smallest(m, prev);
        assert forall|i: nat| i < len implies map_min_value(m, len).unwrap() <= m.index(i) by {
            if i < prev { } else { assert(i == prev); }
        }
        if map_min_value(m, prev).unwrap() < m.index(prev) {
            assert(map_min_value(m, len).unwrap() == map_min_value(m, prev).unwrap());
        } else {
            assert(map_min_value(m, len).unwrap() == m.index(prev));
            assert(m.contains_key(prev));
        }
    }
}
}
