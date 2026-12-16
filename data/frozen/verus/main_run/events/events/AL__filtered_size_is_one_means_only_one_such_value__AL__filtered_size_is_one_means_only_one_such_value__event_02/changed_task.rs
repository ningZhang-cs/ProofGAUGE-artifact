use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

#[verifier::external_body]
pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{unimplemented!()}


#[verifier::external_body]
pub proof fn filtered_size_is_zero_means_no_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures (m.filter(f).len() == 0) == (forall |v: V| !(#[trigger] m.contains(v) && f(v)))
{ unimplemented!()}


pub open spec fn keep_value(value: u64, excluded: u64) -> bool {
    value != excluded
}

pub fn keep_unless_excluded(value: u64, excluded: u64) -> (keep: bool)
    ensures keep == keep_value(value, excluded)
{
    value != excluded
}

pub proof fn filtered_size_is_one_means_only_one_such_value(m: Multiset<u64>, f: spec_fn(u64) -> bool, excluded: u64)
    ensures
        (m.filter(|v: u64| f(v) && keep_value(v, excluded)).len() == 1) == {
            &&& exists |v| #[trigger] m.contains(v) && (f(v) && keep_value(v, excluded))
            &&& forall |v| #[trigger] m.contains(v) && (f(v) && keep_value(v, excluded)) ==> {
                &&& m.count(v) == 1
                &&& forall |u: u64| #[trigger] m.contains(u) && (f(u) && keep_value(u, excluded)) ==> u == v
            }
        }
{
}

}
