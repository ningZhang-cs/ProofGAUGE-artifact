use vstd::prelude::*;
fn main() {}
verus! {

// Decide whether an element survives the union's exclusion filter.
pub fn include_in_union(in_left: bool, in_right: bool, excluded: bool) -> (include: bool)
    ensures
        include == ((in_left || in_right) && !excluded),
{
    (in_left || in_right) && !excluded
}

pub proof fn set_map_union<A, B>(s1: Set<A>, s2: Set<A>, excluded: Set<A>, f: spec_fn(A) -> B)
    ensures
        ((s1 + s2) - excluded).map(f) == (s1 - excluded).map(f) + (s2 - excluded).map(f),
{
    assert forall|b: B| ((s1 + s2) - excluded).map(f).contains(b)
        <==> ((s1 - excluded).map(f) + (s2 - excluded).map(f)).contains(b) by {
        if ((s1 + s2) - excluded).map(f).contains(b) {
            let x = choose|x: A| ((s1 + s2) - excluded).contains(x) && b == f(x);
            if s1.contains(x) {
                assert((s1 - excluded).contains(x));
                assert((s1 - excluded).map(f).contains(b));
            } else {
                assert((s2 - excluded).contains(x));
                assert((s2 - excluded).map(f).contains(b));
            }
        } else if ((s1 - excluded).map(f) + (s2 - excluded).map(f)).contains(b) {
            if (s1 - excluded).map(f).contains(b) {
                let x = choose|x: A| (s1 - excluded).contains(x) && b == f(x);
                assert(((s1 + s2) - excluded).contains(x));
                assert(((s1 + s2) - excluded).map(f).contains(b));
            } else {
                let x = choose|x: A| (s2 - excluded).contains(x) && b == f(x);
                assert(((s1 + s2) - excluded).contains(x));
                assert(((s1 + s2) - excluded).map(f).contains(b));
            }
        }
    }
    assert(((s1 + s2) - excluded).map(f) =~= (s1 - excluded).map(f) + (s2 - excluded).map(f));
}

} // verus!
