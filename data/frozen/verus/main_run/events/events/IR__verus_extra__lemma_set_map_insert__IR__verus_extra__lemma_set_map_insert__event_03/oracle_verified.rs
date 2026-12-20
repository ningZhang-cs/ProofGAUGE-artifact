use vstd::prelude::*;
fn main() {}
verus! {

proof fn map_one<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall |y: B| s.insert(x).map(f).contains(y) implies s.map(f).insert(f(x)).contains(y) by {
        let a = choose |a: A| s.insert(x).contains(a) && f(a) == y;
        if a != x { assert(s.contains(a)); assert(s.map(f).contains(y)); }
    }
    assert forall |y: B| s.map(f).insert(f(x)).contains(y) implies s.insert(x).map(f).contains(y) by {
        if y == f(x) { assert(s.insert(x).contains(x)); }
        else { let a = choose |a: A| s.contains(a) && f(a) == y; assert(s.insert(x).contains(a)); }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: Option<A>)
    ensures
        (match x { Some(value) => s.insert(value), None => s }).map(f)
            == match x { Some(value) => s.map(f).insert(f(value)), None => s.map(f) },
{
    if let Some(value) = x { map_one(s, f, value); }
}

} // verus!
