use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures s.push(e).to_set() == s.to_set().insert(e)
{ unimplemented!() }

pub open spec fn with_nonempty_default<A>(s: Seq<A>, fallback: A) -> Seq<A> {
    if s.len() == 0 { seq![fallback] } else { s }
}

pub proof fn map_values_to_set_eq_to_set_mk_map_values<A, B>(s: Seq<A>, map: spec_fn(A) -> B, fallback: A)
    ensures
        with_nonempty_default(s, fallback).map_values(map).to_set()
            == with_nonempty_default(s, fallback).to_set().mk_map(map).values(),
        with_nonempty_default(s, fallback).map_values(map).to_set().contains(
            if s.len() == 0 { map(fallback) } else { map(s[0]) }),
{
}

}
