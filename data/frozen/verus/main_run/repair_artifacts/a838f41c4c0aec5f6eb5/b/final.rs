use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>, fallback: V)
    ensures
        (forall |v| m.count(v) == 0) == (m.len() == 0),
        m.len() == 0 ==> m.insert(fallback).count(fallback) == 1,
{
    broadcast use group_multiset_axioms;
    if forall |v: V| m.count(v) == 0 {
        assert(m =~= Multiset::<V>::empty());
    }
    if m.len() == 0 {
        assert forall |v: V| m.count(v) == 0 by {
            assert(m.count(v) <= m.len());
        }
    }
}

pub fn ensure_nonempty(v: &mut Vec<u64>, fallback: u64)
    requires old(v)@.to_multiset().len() == old(v)@.len(),
    ensures
        v@.len() > 0,
        old(v)@.len() == 0 ==> v@ == old(v)@.push(fallback),
        old(v)@.len() > 0 ==> v@ == old(v)@,
        old(v)@.len() == 0 ==> forall |x: u64| old(v)@.to_multiset().count(x) == 0,
        old(v)@.len() == 0 ==> old(v)@.to_multiset().insert(fallback).count(fallback) == 1,
{
    if v.len() == 0 {
        proof { len_is_zero_means_count_for_each_value_is_zero(v@.to_multiset(), fallback); }
        v.push(fallback);
    }
}

}
