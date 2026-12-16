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

pub open spec fn map_min_value(values: Seq<nat>, idx: nat) -> nat
    decreases idx,
{
    if idx === 0 {
        values[0]
    } else {
        min(map_min_value(values, (idx - 1) as nat), values[idx as int])
    }
}

proof fn map_min_value_smallest(values: Seq<nat>, idx: nat)
    requires
        idx < values.len(),
    ensures
        forall|i: nat| i <= idx ==> map_min_value(values, idx) <= values[i as int],
        exists|i: nat| i <= idx && values[i as int] == map_min_value(values, idx),
    decreases idx,
{
    if idx == 0 {
        assert(map_min_value(values, idx) == values[0]);
        assert(exists|i: nat| i <= idx && values[i as int] == map_min_value(values, idx)) by {
            assert(values[0int] == map_min_value(values, idx));
        }
    } else {
        let prev = (idx - 1) as nat;
        map_min_value_smallest(values, prev);
        let old_min = map_min_value(values, prev);
        assert(map_min_value(values, idx) == min(old_min, values[idx as int]));
        assert(map_min_value(values, idx) <= old_min);
        assert(map_min_value(values, idx) <= values[idx as int]);
        assert forall|n: nat| n <= idx implies map_min_value(values, idx) <= values[n as int] by {
            if n < idx {
                assert(n <= prev);
            }
        }
        if old_min < values[idx as int] {
            assert(map_min_value(values, idx) == old_min);
            let witness = choose|i: nat| i <= prev && values[i as int] == old_min;
            assert(witness <= idx && values[witness as int] == map_min_value(values, idx));
        } else {
            assert(map_min_value(values, idx) == values[idx as int]);
            assert(idx <= idx && values[idx as int] == map_min_value(values, idx));
        }
    }
}


}
