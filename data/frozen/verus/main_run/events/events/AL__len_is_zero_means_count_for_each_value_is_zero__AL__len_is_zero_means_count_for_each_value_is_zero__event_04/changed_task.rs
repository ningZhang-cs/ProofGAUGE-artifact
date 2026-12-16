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
}

}
