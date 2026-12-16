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
    let left = s1 - excluded;
    let right = s2 - excluded;
    assert((s1 + s2) - excluded =~= left + right);
    assert((left + right).map(f) =~= left.map(f) + right.map(f)) by {
        assert forall|b: B| (left + right).map(f).contains(b) <==> (left.map(f) + right.map(f)).contains(b) by {
            if (left + right).map(f).contains(b) {
                let x = choose|x: A| (left + right).contains(x) && b == f(x);
                if left.contains(x) {
                    assert(left.map(f).contains(b));
                } else {
                    assert(right.contains(x));
                    assert(right.map(f).contains(b));
                }
            }
            if (left.map(f) + right.map(f)).contains(b) {
                if left.map(f).contains(b) {
                    let x = choose|x: A| left.contains(x) && b == f(x);
                    assert((left + right).contains(x));
                } else {
                    assert(right.map(f).contains(b));
                    let x = choose|x: A| right.contains(x) && b == f(x);
                    assert((left + right).contains(x));
                }
            }
        }
    }
}

} // verus!
