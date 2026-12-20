use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>, v: V)
    ensures
        (forall |x| m.count(x) == 0) == (m.len() == 0),
        (forall |x| m.remove(v).count(x) == 0) == (m.remove(v).len() == 0),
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
    let removed = m.remove(v);
    if forall |x: V| removed.count(x) == 0 {
        assert(removed =~= Multiset::<V>::empty());
    }
    if removed.len() == 0 {
        assert forall |x: V| removed.count(x) == 0 by {
            assert(removed.count(x) <= removed.len());
        }
    }
}

}
