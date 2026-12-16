use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn source_union<A>(s1: Set<A>, s2: Set<A>) -> Set<A> {
    Set::new(|a: A| s1.contains(a) || s2.contains(a))
}

pub proof fn set_map_union<A, B>(s1: Set<A>, s2: Set<A>, f: spec_fn(A) -> B)
    ensures
        source_union(s1, s2).map(f) == s1.map(f) + s2.map(f),
{
    assert(source_union(s1, s2) =~= s1 + s2);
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
}

} // verus!
