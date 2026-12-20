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
    broadcast use group_multiset_axioms;
    let s = m.filter(|v: u64| f(v) && keep_value(v, excluded));
    if s.len() == 1 {
        let v = s.choose();
        assert(s.count(v) > 0);
        assert(m.contains(v) && (f(v) && keep_value(v, excluded)));
        let one = Multiset::singleton(v);
        assert(one.subset_of(s)) by {
            assert forall |x: u64| one.count(x) <= s.count(x) by {
                if x != v { axiom_multiset_singleton_different(v, x); }
            }
        }
        let rest = s.sub(one);
        assert(rest.len() == 0);
        len_is_zero_means_count_for_each_value_is_zero(rest);
        assert forall |u: u64| m.contains(u) && (f(u) && keep_value(u, excluded)) implies u == v by {
            assert(s.count(u) > 0);
            if u != v {
                axiom_multiset_singleton_different(v, u);
                assert(rest.count(u) == s.count(u));
            }
        }
        assert forall |u: u64| m.contains(u) && (f(u) && keep_value(u, excluded)) implies {
            &&& m.count(u) == 1
            &&& forall |w: u64| m.contains(w) && (f(w) && keep_value(w, excluded)) ==> w == u
        } by {
            assert(u == v);
            assert(s.count(u) <= s.len());
        }
    } else if exists |v: u64| m.contains(v) && (f(v) && keep_value(v, excluded)) {
        if forall |v: u64| m.contains(v) && (f(v) && keep_value(v, excluded)) ==> {
            &&& m.count(v) == 1
            &&& forall |u: u64| m.contains(u) && (f(u) && keep_value(u, excluded)) ==> u == v
        } {
            let v = choose |v: u64| m.contains(v) && (f(v) && keep_value(v, excluded));
            let one = Multiset::singleton(v);
            assert forall |u: u64| s.count(u) == one.count(u) by {
                if u != v {
                    axiom_multiset_singleton_different(v, u);
                    assert(!m.contains(u) || !(f(u) && keep_value(u, excluded)));
                }
            }
            assert(s =~= one);
            assert(s.len() == 1);
        }
    }
}

}
