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
    lemma_multiset_empty_len(m.active);
    lemma_multiset_empty_len(m.buffered);
    if m.active.len() + m.buffered.len() == 0 {
        assert forall|v: V| m.active.count(v) + m.buffered.count(v) == 0 by {
            axiom_count_le_len(m.active, v);
            axiom_count_le_len(m.buffered, v);
        }
    } else {
        if m.active.len() != 0 {
            assert(exists|v: V| 0 < m.active.count(v));
            let v = choose|v: V| 0 < m.active.count(v);
            assert(m.active.count(v) + m.buffered.count(v) > 0);
        } else {
            assert(exists|v: V| 0 < m.buffered.count(v));
            let v = choose|v: V| 0 < m.buffered.count(v);
            assert(m.active.count(v) + m.buffered.count(v) > 0);
        }
    }
}

}
