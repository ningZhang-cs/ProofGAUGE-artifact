use vstd::prelude::*;

fn main() {}
pub type NodeId = nat;

verus!{

// File: spec/utils.rs
pub open spec fn map_contains_value<K, V>(
    map: Map<K, V>,
    val: V,
) -> bool
{
    exists|i: K| #[trigger] map.contains_key(i) && map.index(i) == val
}


// File: spec/cyclicbuffer.rs
pub open spec fn min(x: nat, y: nat) -> nat {
    if x < y {
        x
    } else {
        y
    }
}

pub open spec fn map_min_value(m: Map<NodeId, nat>, idx: nat) -> nat
    decreases idx,
{
    if idx === 0 {
        m.index(0)
    } else {
        min(map_min_value(m, (idx - 1) as nat), m.index(idx))
    }
}

proof fn map_min_value_smallest(m: Map<NodeId, nat>, idx: nat)
    requires
        forall|i| 0 <= i <= idx ==> m.contains_key(i),
    ensures
        forall|n| 0 <= n <= idx as nat ==> map_min_value(m, idx) <= m.index(n),
        map_contains_value(m, map_min_value(m, idx)),
        exists|i: nat| i <= idx && m.contains_key(i) && m.index(i) == map_min_value(m, idx),
    decreases idx,
{
    if idx == 0 {
        assert(m.contains_key(0));
        assert(map_min_value(m, idx) == m.index(0));
        assert(map_contains_value(m, map_min_value(m, idx)));
        assert(exists|i: nat| i <= idx && m.contains_key(i) && m.index(i) == map_min_value(m, idx)) by {
            assert(m.index(0) == map_min_value(m, idx));
        }
    } else {
        let prev = (idx - 1) as nat;
        map_min_value_smallest(m, prev);
        let old_min = map_min_value(m, prev);
        assert(map_min_value(m, idx) == min(old_min, m.index(idx)));
        assert(map_min_value(m, idx) <= old_min);
        assert(map_min_value(m, idx) <= m.index(idx));
        assert forall|n: nat| 0 <= n <= idx implies map_min_value(m, idx) <= m.index(n) by {
            if n < idx {
                assert(n <= prev);
            }
        }
        if old_min < m.index(idx) {
            assert(map_min_value(m, idx) == old_min);
            let witness = choose|i: nat| i <= prev && m.contains_key(i) && m.index(i) == old_min;
            assert(witness <= idx);
        } else {
            assert(map_min_value(m, idx) == m.index(idx));
            assert(m.contains_key(idx));
            assert(exists|i: nat| i <= idx && m.contains_key(i) && m.index(i) == map_min_value(m, idx));
            assert(map_contains_value(m, map_min_value(m, idx)));
        }
    }
}


// Compute the minimum of the nonempty prefix ending at idx.
pub fn prefix_minimum(values: &Vec<u64>, idx: usize) -> (result: u64)
    requires idx < values.len(),
    ensures
        result as nat == map_min_value(
            Map::new(|i: nat| i < values@.len(), |i: nat| values@[i as int] as nat), idx as nat),
        forall|i: int| 0 <= i <= idx ==> result <= values@[i],
    decreases idx,
{
    let result = if idx == 0 {
        values[0]
    } else {
        let previous = prefix_minimum(values, idx - 1);
        let current = values[idx];
        if previous < current { previous } else { current }
    };
    proof {
        let m = Map::new(|i: nat| i < values@.len(), |i: nat| values@[i as int] as nat);
        assert forall|i: nat| 0 <= i <= idx implies m.contains_key(i) by { }
        map_min_value_smallest(m, idx as nat);
    }
    result
}


}
