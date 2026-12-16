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
{
}
}
