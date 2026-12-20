use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn set_image<A, B>(s: Set<A>, f: spec_fn(A) -> B) -> Set<B> {
    Set::new(|y: B| exists |a: A| s.contains(a) && f(a) == y)
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        set_image(s.insert(x), f) == set_image(s, f).insert(f(x)),
        set_image(s.insert(x), f) == s.insert(x).map(f),
{
    assert(set_image(s, f) =~= s.map(f));
    assert(set_image(s.insert(x), f) =~= s.insert(x).map(f));
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| s.insert(x).map(f).contains(y) implies s.map(f).insert(f(x)).contains(y) by {
            let a = choose|a: A| s.insert(x).contains(a) && y == f(a);
            if a != x {
                assert(s.contains(a));
                assert(s.map(f).contains(y));
            }
        }
        assert forall|y: B| s.map(f).insert(f(x)).contains(y) implies s.insert(x).map(f).contains(y) by {
            if y == f(x) {
                assert(s.insert(x).contains(x));
                assert(exists|a: A| s.insert(x).contains(a) && y == f(a));
            } else {
                assert(s.map(f).contains(y));
                let a = choose|a: A| s.contains(a) && y == f(a);
                assert(s.insert(x).contains(a));
                assert(exists|a: A| s.insert(x).contains(a) && y == f(a));
            }
        }
    }
}

} // verus!
