use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn push_if_present<A>(s: Seq<A>, e: Option<A>) -> Seq<A> {
    match e { Some(value) => s.push(value), None => s }
}

pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: Option<A>)
    ensures match e {
        Some(value) => push_if_present(s, e).to_set() == s.to_set().insert(value),
        None => push_if_present(s, e).to_set() == s.to_set(),
    }
{
    assert forall|x: A| s.push(e).to_set().contains(x) == s.to_set().insert(e).contains(x) by {
        vstd::seq_lib::lemma_seq_contains_after_push(s, e, x);
    }
    assert(s.push(e).to_set() =~= s.to_set().insert(e));
}

}
