use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures
        (forall |v| m.count(v) == 0) == (m.len() == 0),
        (m == Multiset::<V>::empty()) == (m.len() == 0),
        m.len() > 0 ==> exists |v: V| m.count(v) > 0,
        forall |v: V| m.count(v) <= m.len(),
{
    lemma_multiset_empty_len(m);
    assert forall |v: V| m.count(v) <= m.len() by {
        axiom_count_le_len(m, v);
    }
    if m.len() == 0 {
        assert forall|v: V| m.count(v) == 0 by {
            axiom_count_le_len(m, v);
        }
    } else {
        assert(exists|v: V| 0 < m.count(v));
    }
}

}
