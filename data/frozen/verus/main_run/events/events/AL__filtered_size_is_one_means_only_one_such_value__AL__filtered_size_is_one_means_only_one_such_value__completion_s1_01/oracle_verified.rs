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


proof fn singleton_iff_len_one<V>(q: Multiset<V>)
    ensures (q.len() == 1) == (exists |v: V| q == #[trigger] Multiset::singleton(v))
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if q.len() == 1 {
        let v = q.choose();
        let s = Multiset::singleton(v);
        assert(s.subset_of(q)) by {
            assert forall |u: V| s.count(u) <= q.count(u) by {
                if u == v { assert(q.count(v) > 0); }
            }
        }
        let r = q.sub(s);
        assert(r.len() == 0);
        len_is_zero_means_count_for_each_value_is_zero(r);
        assert forall |u: V| q.count(u) == s.count(u) by {
            assert(r.count(u) == 0);
        }
        assert(q =~= s);
        assert(q == s);
    } else if exists |v: V| q == #[trigger] Multiset::singleton(v) {
        let v = choose |v: V| q == #[trigger] Multiset::singleton(v);
        assert(q.len() == 1);
    }
}

pub proof fn filtered_size_is_one_means_only_one_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures
        (m.filter(f).len() == 1) == {
            &&& exists |v| #[trigger] m.contains(v) && f(v)
            &&& forall |v| #[trigger] m.contains(v) && f(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
            }
        },
        (m.filter(f).len() <= 1) == (
            forall |v| #[trigger] m.contains(v) && f(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
            }
        )
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let q = m.filter(f);
    singleton_iff_len_one(q);
    assert forall |v: V| (q == #[trigger] Multiset::singleton(v)) == {
        &&& m.contains(v) && f(v)
        &&& m.count(v) == 1
        &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        let s = Multiset::singleton(v);
        if q == s {
            assert(q.count(v) == 1);
            assert forall |u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
                assert(q.count(u) > 0);
                if u != v { assert(s.count(u) == 0); }
            }
        } else if m.contains(v) && f(v) && m.count(v) == 1
            && (forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v) {
            assert forall |u: V| q.count(u) == s.count(u) by {
                if u == v { assert(q.count(u) == 1); }
                else {
                    if q.count(u) > 0 {
                        assert(m.contains(u) && f(u));
                        assert(u == v);
                    }
                    assert(q.count(u) == 0);
                }
            }
            assert(q =~= s);
            assert(q == s);
        }
    }
    filtered_size_is_zero_means_no_such_value(m, f);
    if q.len() == 1 {
        let v = choose |v: V| q == #[trigger] Multiset::singleton(v);
    }
    if (exists |v: V| #[trigger] m.contains(v) && f(v)) &&
        (forall |v: V| #[trigger] m.contains(v) && f(v) ==> {
            &&& m.count(v) == 1
            &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
        }) {
        let v = choose |v: V| #[trigger] m.contains(v) && f(v);
        assert(q == Multiset::singleton(v));
    }
}

}
