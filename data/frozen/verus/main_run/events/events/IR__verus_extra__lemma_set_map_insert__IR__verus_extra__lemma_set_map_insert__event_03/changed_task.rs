use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: Option<A>)
    ensures
        (match x { Some(value) => s.insert(value), None => s }).map(f)
            == match x { Some(value) => s.map(f).insert(f(value)), None => s.map(f) },
{
}

} // verus!
