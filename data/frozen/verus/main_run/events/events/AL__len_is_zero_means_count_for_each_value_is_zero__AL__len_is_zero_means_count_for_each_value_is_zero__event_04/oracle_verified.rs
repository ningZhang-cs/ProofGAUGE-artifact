use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub struct PartitionedMultiset<V> {
    pub active: Multiset<V>,
    pub buffered: Multiset<V>,
}

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: PartitionedMultiset<V>)
    ensures
        (forall |v| m.active.count(v) + m.buffered.count(v) == 0)
            == (m.active.len() + m.buffered.len() == 0),
{
    if forall |v| m.active.count(v) + m.buffered.count(v) == 0 {
        assert forall |v: V| m.active.count(v) == 0 by { }
        assert forall |v: V| m.buffered.count(v) == 0 by { }
        assert(m.active =~= Multiset::<V>::empty());
        assert(m.buffered =~= Multiset::<V>::empty());
    }
}

}
