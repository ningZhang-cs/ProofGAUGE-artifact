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
    let second = match s2 { Some(batch) => batch, None => Set::empty() };
    assert forall |y: T| #[trigger] Set::<S>::empty().map(f).contains(y) implies false by {
        let x = choose |x: S| Set::<S>::empty().contains(x) && f(x) == y;
        assert(!Set::<S>::empty().contains(x));
    }
    assert(Set::<S>::empty().map(f) =~= Set::<T>::empty());
    assert forall |y: T| #[trigger] s1.union(second).map(f).contains(y) implies s1.map(f).union(second.map(f)).contains(y) by {
        let x = choose |x: S| s1.union(second).contains(x) && f(x) == y;
        assert(s1.contains(x) || second.contains(x));
    }
    assert forall |y: T| #[trigger] s1.map(f).union(second.map(f)).contains(y) implies s1.union(second).map(f).contains(y) by {
        if s1.map(f).contains(y) {
            let x = choose |x: S| s1.contains(x) && f(x) == y;
            assert(s1.union(second).contains(x));
        } else {
            let x = choose |x: S| second.contains(x) && f(x) == y;
            assert(s1.union(second).contains(x));
        }
    }
    assert(s1.union(second).map(f) =~= s1.map(f).union(second.map(f)));
}

}
