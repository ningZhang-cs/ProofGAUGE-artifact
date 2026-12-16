use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: Option<A>)
    ensures
        (match x { Some(value) => s.insert(value), None => s }).map(f)
            == match x { Some(value) => s.map(f).insert(f(value)), None => s.map(f) },
{
    match x {
        Some(value) => {
        assert forall|y: B| s.insert(value).map(f).contains(y) <==> s.map(f).insert(f(value)).contains(y) by {
            if s.insert(value).map(f).contains(y) {
                let a = choose|a: A| s.insert(value).contains(a) && y == f(a);
                if a != value {
                    assert(s.contains(a));
                    assert(s.map(f).contains(y));
                }
            }
            if s.map(f).insert(f(value)).contains(y) {
                if y == f(value) {
                    assert(s.insert(value).contains(value));
                    assert(s.insert(value).map(f).contains(y));
                } else {
                    assert(s.map(f).contains(y));
                    let a = choose|a: A| s.contains(a) && y == f(a);
                    assert(s.insert(value).contains(a));
                    assert(s.insert(value).map(f).contains(y));
                }
            }
        }
        assert(s.insert(value).map(f) =~= s.map(f).insert(f(value)));
        },
        None => {},
    }
}

} // verus!
