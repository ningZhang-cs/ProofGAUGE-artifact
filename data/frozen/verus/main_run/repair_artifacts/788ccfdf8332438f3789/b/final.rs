use vstd::prelude::*;

fn main() {}

verus! {

spec fn image_by_witness<S,T>(s: Set<S>, f: spec_fn(S) -> T) -> Set<T> {
    Set::new(|y: T| exists |x: S| s.contains(x) && f(x) == y)
}

proof fn lemma_map_distribute<S,T>(s1: Set<S>, s2: Set<S>, f: spec_fn(S) -> T)
    ensures
        image_by_witness(s1.union(s2), f) == image_by_witness(s1, f).union(image_by_witness(s2, f)),
        image_by_witness(s1.union(s2), f) == s1.union(s2).map(f),
{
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
    assert(image_by_witness(s1, f) =~= s1.map(f));
    assert(image_by_witness(s2, f) =~= s2.map(f));
    assert(image_by_witness(s1.union(s2), f) =~= s1.union(s2).map(f));
}

}
