use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>, v: V)
    ensures
        (forall |x| m.count(x) == 0) == (m.len() == 0),
        (forall |x| m.remove(v).count(x) == 0) == (m.remove(v).len() == 0),
{
}

}
