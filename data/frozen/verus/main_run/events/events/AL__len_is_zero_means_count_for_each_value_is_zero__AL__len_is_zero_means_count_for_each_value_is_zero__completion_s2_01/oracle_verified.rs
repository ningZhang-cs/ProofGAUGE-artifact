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
    if m.len() == 0 {
        assert forall |v: V| m.count(v) == 0 by {
            assert(m.count(v) <= m.len());
        }
        assert(m =~= Multiset::<V>::empty());
    } else {
        if forall |v: V| m.count(v) == 0 {
            assert(m =~= Multiset::<V>::empty());
        }
    }
}
}
