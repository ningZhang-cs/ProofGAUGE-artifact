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


pub proof fn filtered_size_is_one_means_only_one_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures
        forall |v: V| #[trigger] m.contains(v) && f(v) ==> m.count(v) <= m.filter(f).len(),
        (m.filter(f).len() == 1) == {
            &&& exists |v| #[trigger] m.contains(v) && f(v)
            &&& forall |v| #[trigger] m.contains(v) && f(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
            }
        }
{
    let n = m.filter(f);
    assert forall |v: V| m.contains(v) && f(v) implies m.count(v) <= n.len() by {
        assert(n.count(v) == m.count(v));
        assert(n.count(v) <= n.len());
    }
    if n.len() == 1 {
        len_is_zero_means_count_for_each_value_is_zero(n);
        let v = choose |v: V| n.count(v) != 0;
        assert(n.contains(v));
        assert(m.contains(v) && f(v));
        assert(n.count(v) == 1);
        let rest = n.remove(v);
        assert(rest.len() == 0);
        len_is_zero_means_count_for_each_value_is_zero(rest);
        assert forall |u: V| m.contains(u) && f(u) implies u == v by {
            assert(n.contains(u));
            if u != v { assert(rest.count(u) == n.count(u)); }
        }
    } else {
        if exists |v: V| m.contains(v) && f(v) {
            let v = choose |v: V| m.contains(v) && f(v);
            if forall |v: V| m.contains(v) && f(v) ==> (m.count(v) == 1 && forall |u: V| m.contains(u) && f(u) ==> u == v) {
                assert(n.contains(v));
                let rest = n.remove(v);
                assert forall |u: V| rest.count(u) == 0 by {
                    if u == v { assert(n.count(u) == 1); }
                    else if n.count(u) != 0 { assert(m.contains(u) && f(u)); }
                }
                len_is_zero_means_count_for_each_value_is_zero(rest);
                assert(n.len() == 1);
            }
        }
    }
}

}
