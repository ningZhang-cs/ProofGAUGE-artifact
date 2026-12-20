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
        (m.filter(f).len() == 1) == (exists |v: V| m.filter(f) == #[trigger] Multiset::singleton(v)),
        forall |v: V| (m.filter(f) == #[trigger] Multiset::singleton(v)) == {
            &&& m.contains(v) && f(v)
            &&& m.count(v) == 1
            &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
        }
{
    broadcast use group_multiset_axioms;
    let s = m.filter(f);
    assert forall |v: V| (s == #[trigger] Multiset::singleton(v)) == {
        &&& m.contains(v) && f(v)
        &&& m.count(v) == 1
        &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        if s == Multiset::singleton(v) {
            axiom_multiset_singleton(v);
            axiom_filter_count(m, f, v);
            assert(m.contains(v) && f(v));
            assert(m.count(v) == 1);
            assert forall |u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
                axiom_filter_count(m, f, u);
                if u != v {
                    axiom_multiset_singleton_different(v, u);
                }
            }
        } else if m.contains(v) && f(v) && m.count(v) == 1 &&
            (forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v) {
            assert(s =~= Multiset::singleton(v)) by {
                assert forall |u: V| s.count(u) == Multiset::singleton(v).count(u) by {
                    axiom_filter_count(m, f, u);
                    if u == v {
                        axiom_multiset_singleton(v);
                    } else {
                        axiom_multiset_singleton_different(v, u);
                        if s.count(u) > 0 {
                            assert(m.contains(u) && f(u));
                            assert(u == v);
                        }
                    }
                }
            }
        }
    }
    if s.len() == 1 {
        let v = s.choose();
        axiom_choose_count(s);
        axiom_count_le_len(s, v);
        assert(m.contains(v) && f(v));
        assert(m.count(v) == 1);
        assert forall |u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
            if u != v {
                assert(s.remove(v).count(u) == s.count(u));
                assert(s.remove(v).len() == 0);
                axiom_count_le_len(s.remove(v), u);
            }
        }
        assert(s == Multiset::singleton(v));
        assert(exists |v: V| s == #[trigger] Multiset::singleton(v));
    }
    if exists |v: V| s == #[trigger] Multiset::singleton(v) {
        let v = choose |v: V| s == #[trigger] Multiset::singleton(v);
        axiom_len_singleton(v);
        assert(s.len() == 1);
    }
}

}
