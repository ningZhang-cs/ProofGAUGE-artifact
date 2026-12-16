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

pub open spec fn map_min_value(m: Map<NodeId, nat>, len: nat) -> Option<nat>
    decreases len,
{
    if len == 0 { None } else if len == 1 { Some(m.index(0)) } else {
        Some(min(map_min_value(m, (len - 1) as nat).unwrap(), m.index((len - 1) as nat)))
    }
}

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
        assert forall|i: nat| i < len implies map_min_value(m, len).unwrap() <= m.index(i) by {
            assert(i == 0);
        }
        assert(map_contains_value(m, map_min_value(m, len).unwrap()));
        assert(exists|i: nat| i < len && m.contains_key(i) && m.index(i) == map_min_value(m, len).unwrap()) by {
            assert(0 < len && m.contains_key(0) && m.index(0) == map_min_value(m, len).unwrap());
        }
    } else {
        let prev = (len - 1) as nat;
        map_min_value_smallest(m, prev);
        let old_min = map_min_value(m, prev).unwrap();
        let result = map_min_value(m, len).unwrap();
        assert(result == min(old_min, m.index(prev)));
        assert(result <= old_min && result <= m.index(prev));
        assert forall|i: nat| i < len implies result <= m.index(i) by {
            if i < prev {
                assert(old_min <= m.index(i));
            } else {
                assert(i == prev);
            }
        }
        if old_min < m.index(prev) {
            assert(result == old_min);
            let i = choose|i: nat| i < prev && m.contains_key(i) && m.index(i) == old_min;
            assert(i < len && m.contains_key(i) && m.index(i) == result);
        } else {
            assert(result == m.index(prev));
            assert(prev < len && m.contains_key(prev));
        }
        assert(exists|i: nat| i < len && m.contains_key(i) && m.index(i) == result);
        assert(map_contains_value(m, result));
    }
}

}
