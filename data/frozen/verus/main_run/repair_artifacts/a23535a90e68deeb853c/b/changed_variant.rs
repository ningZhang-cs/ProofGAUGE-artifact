use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: Option<A>)
    ensures
        (match x { Some(value) => s.insert(value), None => s }).map(f)
            == match x { Some(value) => s.map(f).insert(f(value)), None => s.map(f) },
{
    assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        if s.insert(x).map(f).contains(y) {
            let a = choose|a: A| s.insert(x).contains(a) && y == f(a);
            if a != x {
                assert(s.contains(a));
                assert(s.map(f).contains(y));
            }
        }
        if s.map(f).insert(f(x)).contains(y) {
            if y == f(x) {
                assert(s.insert(x).contains(x));
                assert(s.insert(x).map(f).contains(y));
            } else {
                assert(s.map(f).contains(y));
                let a = choose|a: A| s.contains(a) && y == f(a);
                assert(s.insert(x).contains(a));
                assert(s.insert(x).map(f).contains(y));
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
