use vstd::prelude::*;

fn main() {}

verus!{

// File: spec/utils.rs
pub open spec fn map_new_count<V>(count: nat, val: V) -> Map<nat, V>
    decreases count,
{
    if count == 0 {
        Map::empty()
    } else {
        map_new_count((count - 1) as nat, val).insert((count - 1) as nat, val)
    }
}

pub open spec fn map_new_rec<V>(dom: nat, val: V) -> Map<nat, V> {
    map_new_count(dom + 1, val)
}

proof fn map_new_count_dom_finite_induction<V>(count: nat, val: V)
    ensures
        map_new_count(count, val).dom().finite(),
        forall|n: nat| n < count <==> map_new_count(count, val).contains_key(n),
        forall|n| (#[trigger] map_new_count(count, val).contains_key(n)) ==> map_new_count(count, val)[n] == val,
    decreases count
{
    if count > 0 {
        map_new_count_dom_finite_induction((count - 1) as nat, val);
    }
}

pub proof fn map_new_rec_dom_finite<V>(dom: nat, val: V)
    ensures
        map_new_rec(dom, val).dom().finite(),
        forall|n: nat| 0 <= n <= dom <==> map_new_rec(dom, val).contains_key(n),
        forall|n|
            (#[trigger] map_new_rec(dom, val).contains_key(n)) ==> map_new_rec(dom, val)[n] == val,
{
    map_new_count_dom_finite_induction(dom + 1, val);
}


}
