use vstd::prelude::*;

fn main() {}

verus!{


pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures s.push(e).push(e).to_set() == s.to_set().insert(e)
{
    s.lemma_push_to_set_commute(e);
    s.push(e).lemma_push_to_set_commute(e);
}


pub fn push_twice(v: &mut Vec<u64>, e: u64)
    ensures
        v@ == old(v)@.push(e).push(e),
        v@.to_set() == old(v)@.to_set().insert(e),
{
    let ghost before = v@;
    v.push(e);
    v.push(e);
    proof { push_to_set_eq_to_set_insert(before, e); }
}

}
