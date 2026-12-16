use vstd::prelude::*;

fn main() {}

verus! {

// The second batch may be absent, which is treated as an empty set.
proof fn lemma_map_distribute<S,T>(s1: Set<S>, s2: Option<Set<S>>, f: spec_fn(S) -> T)
    ensures
        s1.union(match s2 { Some(batch) => batch, None => Set::empty() }).map(f)
            == s1.map(f).union(match s2 { Some(batch) => batch.map(f), None => Set::empty() }),
        Set::<S>::empty().map(f) == Set::<T>::empty()
{
    assert(Set::<S>::empty().map(f) =~= Set::<T>::empty());
    let s2 = match s2 { Some(batch) => batch, None => Set::empty() };
    assert forall|y: T| s1.union(s2).map(f).contains(y) <==> s1.map(f).union(s2.map(f)).contains(y) by {
        if s1.union(s2).map(f).contains(y) {
            let x = choose|x: S| s1.union(s2).contains(x) && y == f(x);
            if s1.contains(x) {
                assert(s1.map(f).contains(y));
            } else {
                assert(s2.contains(x));
                assert(s2.map(f).contains(y));
            }
        }
        if s1.map(f).union(s2.map(f)).contains(y) {
            if s1.map(f).contains(y) {
                let x = choose|x: S| s1.contains(x) && y == f(x);
                assert(s1.union(s2).contains(x));
                assert(s1.union(s2).map(f).contains(y));
            } else {
                let x = choose|x: S| s2.contains(x) && y == f(x);
                assert(s1.union(s2).contains(x));
                assert(s1.union(s2).map(f).contains(y));
            }
        }
    }
    assert(s1.union(s2).map(f) =~= s1.map(f).union(s2.map(f)));
}

}
