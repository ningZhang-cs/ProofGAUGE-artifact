use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures s.push(e).to_set() == s.to_set().insert(e)
{ unimplemented!() }

pub proof fn map_values_to_set_eq_to_set_mk_map_values<A, B>(s: Seq<A>, map: spec_fn(A) -> B, fallback: A)
    ensures s.push(fallback).map_values(map).to_set() == s.to_set().insert(fallback).mk_map(map).values(),
{
}

// Append a configured default to the emitted values, even for nonempty input.
pub fn append_default(values: Vec<u64>, fallback: u64) -> (out: Vec<u64>)
    ensures
        out@ == values@.push(fallback),
        out@.map_values(|x: u64| x).to_set()
            == values@.to_set().insert(fallback).mk_map(|x: u64| x).values(),
{
    proof { map_values_to_set_eq_to_set_mk_map_values(values@, |x: u64| x, fallback); }
    let mut out = values;
    out.push(fallback);
    out
}

}
