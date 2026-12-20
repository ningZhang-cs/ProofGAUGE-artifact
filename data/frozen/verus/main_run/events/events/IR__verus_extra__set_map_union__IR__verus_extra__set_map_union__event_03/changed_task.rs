use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn set_map_union<A, B>(s1: Set<A>, s2: Option<Set<A>>, f: spec_fn(A) -> B)
    ensures
        (s1 + s2.unwrap_or(Set::empty())).map(f) == s1.map(f) + s2.unwrap_or(Set::empty()).map(f),
        s2.is_none() ==> (s1 + s2.unwrap_or(Set::empty())).map(f) == s1.map(f),
{
}

} // verus!
