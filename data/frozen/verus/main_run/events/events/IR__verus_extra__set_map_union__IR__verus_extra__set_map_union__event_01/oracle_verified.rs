use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn set_map_union<A, B>(s1: Set<A>, s2: Set<A>, f: spec_fn(A) -> B)
    ensures
        (s1 + s2).map(f) == s1.map(f) + s2.map(f),
        (forall |x: A, y: A| #![trigger f(x), f(y)] f(x) == f(y) ==> x == y) ==>
            (s1 * s2).map(f) == s1.map(f) * s2.map(f),
{
    assert forall |b: B| (s1 + s2).map(f).contains(b) <==> (s1.map(f) + s2.map(f)).contains(b) by {
        if (s1 + s2).map(f).contains(b) {
            let a = choose |a: A| (s1 + s2).contains(a) && f(a) == b;
            assert(s1.contains(a) || s2.contains(a));
            if s1.contains(a) { assert(s1.map(f).contains(b)); }
            else { assert(s2.map(f).contains(b)); }
        } else if (s1.map(f) + s2.map(f)).contains(b) {
            if s1.map(f).contains(b) {
                let a = choose |a: A| s1.contains(a) && f(a) == b;
                assert((s1 + s2).contains(a));
                assert((s1 + s2).map(f).contains(b));
            } else {
                let a = choose |a: A| s2.contains(a) && f(a) == b;
                assert((s1 + s2).contains(a));
                assert((s1 + s2).map(f).contains(b));
            }
        }
    }
    assert((s1 + s2).map(f) =~= s1.map(f) + s2.map(f));
    if forall |x: A, y: A| #![trigger f(x), f(y)] f(x) == f(y) ==> x == y {
        assert forall |b: B| (s1 * s2).map(f).contains(b) <==> (s1.map(f) * s2.map(f)).contains(b) by {
            if (s1 * s2).map(f).contains(b) {
                let a = choose |a: A| (s1 * s2).contains(a) && f(a) == b;
                assert(s1.map(f).contains(b));
                assert(s2.map(f).contains(b));
            } else if (s1.map(f) * s2.map(f)).contains(b) {
                let a1 = choose |a: A| s1.contains(a) && f(a) == b;
                let a2 = choose |a: A| s2.contains(a) && f(a) == b;
                assert(a1 == a2);
                assert((s1 * s2).contains(a1));
                assert((s1 * s2).map(f).contains(b));
            }
        }
        assert((s1 * s2).map(f) =~= s1.map(f) * s2.map(f));
    }
}

} // verus!
