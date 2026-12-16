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
}

} // verus!
