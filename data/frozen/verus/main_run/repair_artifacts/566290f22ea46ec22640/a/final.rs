use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn set_map_union<A, B>(s1: Set<A>, s2: Option<Set<A>>, f: spec_fn(A) -> B)
    ensures
        (s1 + s2.unwrap_or(Set::empty())).map(f) == s1.map(f) + s2.unwrap_or(Set::empty()).map(f),
        s2.is_none() ==> (s1 + s2.unwrap_or(Set::empty())).map(f) == s1.map(f),
{
    let s2 = s2.unwrap_or(Set::empty());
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
