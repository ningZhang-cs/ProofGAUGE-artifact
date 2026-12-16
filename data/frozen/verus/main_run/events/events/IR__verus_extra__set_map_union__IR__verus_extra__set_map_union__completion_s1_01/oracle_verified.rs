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
    reveal(Set::map);
    assert(((s1 + s2) - excluded) =~= ((s1 - excluded) + (s2 - excluded)));
    assert(((s1 - excluded) + (s2 - excluded)).map(f) =~= (s1 - excluded).map(f) + (s2 - excluded).map(f)) by {
        assert forall |b: B| ((s1 - excluded) + (s2 - excluded)).map(f).contains(b) <==> ((s1 - excluded).map(f) + (s2 - excluded).map(f)).contains(b) by {
            let l = s1 - excluded;
            let r = s2 - excluded;
            if (l + r).map(f).contains(b) {
                let a = choose |a: A| (l + r).contains(a) && f(a) == b;
                assert(l.contains(a) || r.contains(a));
                if l.contains(a) { assert(l.map(f).contains(b)); }
                else { assert(r.map(f).contains(b)); }
            }
            if l.map(f).contains(b) {
                let a = choose |a: A| l.contains(a) && f(a) == b;
                assert((l + r).contains(a));
                assert((l + r).map(f).contains(b));
            }
            if r.map(f).contains(b) {
                let a = choose |a: A| r.contains(a) && f(a) == b;
                assert((l + r).contains(a));
                assert((l + r).map(f).contains(b));
            }
        }
    }
}

} // verus!
