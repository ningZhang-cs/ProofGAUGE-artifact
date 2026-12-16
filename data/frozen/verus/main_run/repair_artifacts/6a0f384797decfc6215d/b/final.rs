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
    let g = |v: u64| f(v) && keep_value(v, excluded);
    let s = m.filter(g);
    if s.len() == 1 {
        let v = s.choose();
        axiom_choose_count(s);
        assert(m.contains(v) && g(v));
        assert(exists |v| #[trigger] m.contains(v) && g(v));
        assert(Multiset::singleton(v).subset_of(s)) by {
            assert forall |u: u64| Multiset::singleton(v).count(u) <= s.count(u) by {
                if u == v {
                    axiom_multiset_singleton(v);
                } else {
                    axiom_multiset_singleton_different(v, u);
                }
            }
        }
        axiom_len_sub(s, Multiset::singleton(v));
        assert(s.remove(v).len() == 0);
        assert forall |u: u64| #[trigger] m.contains(u) && g(u) implies {
            &&& m.count(u) == 1
            &&& forall |w: u64| #[trigger] m.contains(w) && g(w) ==> w == u
        } by {
            assert(s.count(u) > 0);
            assert(s.count(u) <= s.len());
            assert(u == v) by {
                if u != v {
                    assert(s.remove(v).count(u) == s.count(u));
                    axiom_count_le_len(s.remove(v), u);
                }
            }
            assert forall |w: u64| #[trigger] m.contains(w) && g(w) implies w == u by {
                if w != v {
                    assert(s.remove(v).count(w) == s.count(w));
                    axiom_count_le_len(s.remove(v), w);
                }
            }
        }
    } else {
        if (exists |v| #[trigger] m.contains(v) && g(v)) &&
            (forall |v| #[trigger] m.contains(v) && g(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: u64| #[trigger] m.contains(u) && g(u) ==> u == v
            }) {
            let v = choose |v| #[trigger] m.contains(v) && g(v);
            assert(m.count(v) == 1);
            assert forall |u: u64| #[trigger] m.contains(u) && g(u) implies u == v by {
            }
            assert(s =~= Multiset::singleton(v)) by {
                assert forall |u: u64| s.count(u) == Multiset::singleton(v).count(u) by {
                    axiom_filter_count(m, g, u);
                    if u == v {
                        axiom_multiset_singleton(v);
                    } else {
                        axiom_multiset_singleton_different(v, u);
                        if s.count(u) > 0 {
                            assert(m.contains(u) && g(u));
                            assert(u == v);
                        }
                    }
                }
            }
            axiom_len_singleton(v);
            assert(s.len() == 1);
        }
    }
}

}
