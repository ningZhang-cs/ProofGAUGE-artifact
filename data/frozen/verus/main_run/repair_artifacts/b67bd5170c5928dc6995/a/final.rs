use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>, v: V)
    ensures
        (forall |x| m.count(x) == 0) == (m.len() == 0),
        (forall |x| m.remove(v).count(x) == 0) == (m.remove(v).len() == 0),
{
    lemma_multiset_empty_len(m);
    if m.len() == 0 {
        assert forall|v: V| m.count(v) == 0 by {
            axiom_count_le_len(m, v);
        }
    } else {
        assert(exists|v: V| 0 < m.count(v));
    }
    let removed = m.remove(v);
    lemma_multiset_empty_len(removed);
    if removed.len() == 0 {
        assert forall|x: V| removed.count(x) == 0 by {
            axiom_count_le_len(removed, x);
        }
    } else {
        assert(exists|x: V| 0 < removed.count(x));
    }
}

}
