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
}

}
