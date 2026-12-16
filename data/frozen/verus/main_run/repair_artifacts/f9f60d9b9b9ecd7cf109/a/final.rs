use vstd::prelude::*;

fn main() {}

verus!{


pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures
        s.push(e).to_set() == s.to_set().insert(e),
        forall |next: A| s.push(e).push(next).to_set() == s.to_set().insert(e).insert(next),
{
    s.lemma_push_to_set_commute(e);
    assert forall |next: A| s.push(e).push(next).to_set() == s.to_set().insert(e).insert(next) by {
        s.push(e).lemma_push_to_set_commute(next);
    }
}

}
