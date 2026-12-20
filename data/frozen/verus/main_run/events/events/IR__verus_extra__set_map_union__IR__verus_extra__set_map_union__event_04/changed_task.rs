use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn source_union<A>(s1: Set<A>, s2: Set<A>) -> Set<A> {
    Set::new(|a: A| s1.contains(a) || s2.contains(a))
}

pub proof fn set_map_union<A, B>(s1: Set<A>, s2: Set<A>, f: spec_fn(A) -> B)
    ensures
        source_union(s1, s2).map(f) == s1.map(f) + s2.map(f),
{
}

} // verus!
