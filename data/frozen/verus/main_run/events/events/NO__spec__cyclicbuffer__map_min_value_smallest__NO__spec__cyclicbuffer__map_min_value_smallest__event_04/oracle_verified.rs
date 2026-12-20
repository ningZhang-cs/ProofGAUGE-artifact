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


pub open spec fn min(x: nat, y: nat) -> nat { if x < y { x } else { y } }
// Prefix minima are now defined directly on the buffer sequence.
pub open spec fn map_min_value(values: Seq<nat>, idx: nat) -> nat
    decreases idx,
{
    if idx == 0 { values[0] } else {
        min(map_min_value(values, (idx - 1) as nat), values[idx as int])
    }
}
proof fn map_min_value_smallest(values: Seq<nat>, idx: nat)
    requires idx < values.len(),
    ensures
        forall|i: nat| i <= idx ==> map_min_value(values, idx) <= values[i as int],
        exists|i: nat| i <= idx && values[i as int] == map_min_value(values, idx),
    decreases idx,
{
    if idx == 0 {
        assert(values[0] == map_min_value(values, idx));
        assert(exists|i: nat| i <= idx && values[i as int] == map_min_value(values, idx)) by { assert(values[0] == map_min_value(values, idx)); }
    } else {
        let prev = (idx - 1) as nat;
        map_min_value_smallest(values, prev);
        assert forall|i: nat| i <= idx implies map_min_value(values, idx) <= values[i as int] by {
            if i < idx { assert(i <= prev); }
        }
        if map_min_value(values, prev) < values[idx as int] {
            assert(map_min_value(values, idx) == map_min_value(values, prev));
            let i = choose|i: nat| i <= prev && values[i as int] == map_min_value(values, prev);
            assert(i <= idx && values[i as int] == map_min_value(values, idx));
        } else {
            assert(map_min_value(values, idx) == values[idx as int]);
            assert(exists|i: nat| i <= idx && values[i as int] == map_min_value(values, idx)) by { assert(values[idx as int] == map_min_value(values, idx)); }
        }
    }
}
}
