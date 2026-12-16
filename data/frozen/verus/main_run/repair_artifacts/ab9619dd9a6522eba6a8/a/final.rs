use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn set_map_union<A, B>(s1: Set<A>, s2: Set<A>, f: spec_fn(A) -> B)
    ensures
        (s1 + s2).map(f) == s1.map(f) + s2.map(f),
        (forall |x: A, y: A| #![trigger f(x), f(y)] f(x) == f(y) ==> x == y) ==>
            (s1 * s2).map(f) == s1.map(f) * s2.map(f),
{
    assert((s1 + s2).map(f) =~= s1.map(f) + s2.map(f)) by {
        assert forall|b: B| (s1 + s2).map(f).contains(b) <==> (s1.map(f) + s2.map(f)).contains(b) by {
            if (s1 + s2).map(f).contains(b) {
                let x = choose|x: A| (s1 + s2).contains(x) && b == f(x);
                if s1.contains(x) {
                    assert(s1.map(f).contains(b));
                } else {
                    assert(s2.contains(x));
                    assert(s2.map(f).contains(b));
                }
            }
            if (s1.map(f) + s2.map(f)).contains(b) {
                if s1.map(f).contains(b) {
                    let x = choose|x: A| s1.contains(x) && b == f(x);
                    assert((s1 + s2).contains(x));
                } else {
                    assert(s2.map(f).contains(b));
                    let x = choose|x: A| s2.contains(x) && b == f(x);
                    assert((s1 + s2).contains(x));
                }
            }
        }
    }
    if forall |x: A, y: A| #![trigger f(x), f(y)] f(x) == f(y) ==> x == y {
        assert((s1 * s2).map(f) =~= s1.map(f) * s2.map(f)) by {
            assert forall|b: B| (s1 * s2).map(f).contains(b) <==> (s1.map(f) * s2.map(f)).contains(b) by {
                if (s1 * s2).map(f).contains(b) {
                    let x = choose|x: A| (s1 * s2).contains(x) && b == f(x);
                    assert(s1.map(f).contains(b));
                    assert(s2.map(f).contains(b));
                }
                if (s1.map(f) * s2.map(f)).contains(b) {
                    let x = choose|x: A| s1.contains(x) && b == f(x);
                    let y = choose|y: A| s2.contains(y) && b == f(y);
                    assert(f(x) == f(y));
                    assert(x == y);
                    assert((s1 * s2).contains(x));
                    assert((s1 * s2).map(f).contains(b));
                }
            }
        }
    }
}

} // verus!
