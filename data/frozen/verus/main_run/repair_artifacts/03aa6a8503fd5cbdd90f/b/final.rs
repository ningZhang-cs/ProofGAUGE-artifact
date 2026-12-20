use vstd::prelude::*;

fn main() {}

verus!{

// File: spec/utils.rs
pub open spec fn map_new_rec<V>(dom: nat, val: V, first: V) -> Map<nat, V>
    decreases dom,
    when dom >= 0
{
    if dom == 0 {
        map![ dom => first]
    } else {
        map_new_rec((dom - 1) as nat, val, first).insert(dom, val)
    }
}

// Materialize the inclusive map as a vector for executable callers.
pub fn map_values(dom: usize, first: u64, val: u64) -> (values: Vec<u64>)
    requires dom < 1024,
    ensures
        values.len() == dom + 1,
        forall|i: int| 0 <= i < values.len() ==>
            values[i] == map_new_rec(dom as nat, val, first)[i as nat],
{
    proof { map_new_rec_dom_finite(dom as nat, val, first); }
    let mut values = Vec::new();
    values.push(first);
    while values.len() <= dom
        invariant
            1 <= values.len() <= dom + 1,
            dom < 1024,
            forall|i: int| 0 <= i < values.len() ==>
                values[i] == if i == 0 { first } else { val },
        decreases dom + 1 - values.len(),
    {
        values.push(val);
    }
    proof {
        map_new_rec_dom_finite(dom as nat, val, first);
        assert forall|i: int| 0 <= i < values.len() implies
            values[i] == map_new_rec(dom as nat, val, first)[i as nat] by {
            assert(map_new_rec(dom as nat, val, first).contains_key(i as nat));
        }
    }
    values
}

proof fn map_new_rec_dom_finite_induction<V>(dom: nat, val: V, first: V)
    ensures
        map_new_rec(dom, val, first).dom().finite(),
        forall|n: nat| 0 <= n <= dom <==> map_new_rec(dom, val, first).contains_key(n),
        forall|n| (#[trigger] map_new_rec(dom, val, first).contains_key(n)) ==>
            map_new_rec(dom, val, first)[n] == if n == 0 { first } else { val },
    decreases dom
{
    if dom > 0 {
        map_new_rec_dom_finite_induction((dom - 1) as nat, val, first);
    }
}

pub proof fn map_new_rec_dom_finite<V>(dom: nat, val: V, first: V)
    ensures
        map_new_rec(dom, val, first).dom().finite(),
        forall|n: nat| 0 <= n <= dom <==> map_new_rec(dom, val, first).contains_key(n),
        forall|n|
            (#[trigger] map_new_rec(dom, val, first).contains_key(n)) ==> map_new_rec(dom, val, first)[n] == if n == 0 { first } else { val },
{
    map_new_rec_dom_finite_induction(dom, val, first);
}


}
