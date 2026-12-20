use vstd::prelude::*;

fn main() {}

verus! {

proof fn union_image<S,T>(s1: Set<S>, s2: Set<S>, f: spec_fn(S) -> T)
    ensures s1.union(s2).map(f) == s1.map(f).union(s2.map(f))
{
    assert forall |y: T| #[trigger] s1.union(s2).map(f).contains(y) <==> s1.map(f).union(s2.map(f)).contains(y) by {
        if s1.union(s2).map(f).contains(y) {
            let x = choose |x: S| s1.union(s2).contains(x) && f(x) == y;
            if s1.contains(x) {
                assert(s1.map(f).contains(y));
            } else {
                assert(s2.contains(x));
                assert(s2.map(f).contains(y));
            }
        }
        if s1.map(f).contains(y) {
            let x = choose |x: S| s1.contains(x) && f(x) == y;
            assert(s1.union(s2).contains(x));
            assert(s1.union(s2).map(f).contains(y));
        }
        if s2.map(f).contains(y) {
            let x = choose |x: S| s2.contains(x) && f(x) == y;
            assert(s1.union(s2).contains(x));
            assert(s1.union(s2).map(f).contains(y));
        }
    }
    assert(s1.union(s2).map(f) =~= s1.map(f).union(s2.map(f)));
}

proof fn lemma_map_distribute<S,T>(s1: Set<S>, s2: Set<S>, s3: Set<S>, f: spec_fn(S) -> T)
    ensures s1.union(s2).union(s3).map(f) == s1.map(f).union(s2.map(f)).union(s3.map(f))
{
    union_image(s1, s2, f);
    union_image(s1.union(s2), s3, f);
}

}
