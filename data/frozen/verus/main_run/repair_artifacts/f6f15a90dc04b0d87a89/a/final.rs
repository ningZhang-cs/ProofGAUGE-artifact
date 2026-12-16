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
    if s.len() == 1 {
        let v = s.choose();
        assert(s.count(v) > 0);
        assert(m.contains(v) && f(v));
        let one = Multiset::singleton(v);
        assert(one.subset_of(s)) by {
            assert forall |x: V| one.count(x) <= s.count(x) by {
                if x != v { axiom_multiset_singleton_different(v, x); }
            }
        }
        let rest = s.sub(one);
        assert(rest.len() == 0);
        len_is_zero_means_count_for_each_value_is_zero(rest);
        assert forall |u: V| m.contains(u) && f(u) implies u == v by {
            assert(s.count(u) > 0);
            if u != v {
                axiom_multiset_singleton_different(v, u);
                assert(rest.count(u) == s.count(u));
            }
        }
        assert forall |u: V| s.count(u) == one.count(u) by {
            assert(rest.count(u) == 0);
        }
        assert(s =~= one);
        assert(exists |v: V| s == #[trigger] Multiset::singleton(v));
    }
    if exists |v: V| s == #[trigger] Multiset::singleton(v) {
        let v = choose |v: V| s == #[trigger] Multiset::singleton(v);
        assert(s.len() == 1);
    }
    assert forall |v: V| (s == #[trigger] Multiset::singleton(v)) == {
        &&& m.contains(v) && f(v)
        &&& m.count(v) == 1
        &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        let one = Multiset::singleton(v);
        if s == one {
            assert(s.count(v) == 1);
            assert(m.contains(v) && f(v));
            assert(m.count(v) == 1);
            assert forall |u: V| m.contains(u) && f(u) implies u == v by {
                if u != v {
                    axiom_multiset_singleton_different(v, u);
                    assert(s.count(u) == 0);
                }
            }
        }
        if m.contains(v) && f(v) && m.count(v) == 1
            && (forall |u: V| m.contains(u) && f(u) ==> u == v) {
            assert forall |u: V| s.count(u) == one.count(u) by {
                if u != v {
                    axiom_multiset_singleton_different(v, u);
                    assert(!m.contains(u) || !f(u));
                }
            }
            assert(s =~= one);
        }
    }
}

}
