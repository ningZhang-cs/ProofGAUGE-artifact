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
    let n = m.filter(|v: u64| f(v) && keep_value(v, excluded));
    if n.len() == 1 {
        len_is_zero_means_count_for_each_value_is_zero(n);
        let v = choose |v: u64| n.count(v) != 0;
        assert(n.contains(v));
        assert(m.contains(v) && (f(v) && keep_value(v, excluded)));
        assert(n.count(v) == 1);
        let rest = n.remove(v);
        assert(rest.len() == 0);
        len_is_zero_means_count_for_each_value_is_zero(rest);
        assert forall |u: u64| m.contains(u) && (f(u) && keep_value(u, excluded)) implies u == v by {
            assert(n.contains(u));
            if u != v { assert(rest.count(u) == n.count(u)); }
        }
    } else {
        if exists |v: u64| m.contains(v) && (f(v) && keep_value(v, excluded)) {
            let v = choose |v: u64| m.contains(v) && (f(v) && keep_value(v, excluded));
            if forall |v: u64| m.contains(v) && (f(v) && keep_value(v, excluded)) ==> (m.count(v) == 1 && forall |u: u64| m.contains(u) && (f(u) && keep_value(u, excluded)) ==> u == v) {
                assert(n.contains(v));
                let rest = n.remove(v);
                assert forall |u: u64| rest.count(u) == 0 by {
                    if u == v { assert(n.count(u) == 1); }
                    else if n.count(u) != 0 { assert(m.contains(u) && (f(u) && keep_value(u, excluded))); }
                }
                len_is_zero_means_count_for_each_value_is_zero(rest);
                assert(n.len() == 1);
            }
        }
    }
}

}
