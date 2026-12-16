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
    match e {
        Some(value) => {
            assert forall|x: A| s.push(value).to_set().contains(x) == s.to_set().insert(value).contains(x) by {
                vstd::seq_lib::lemma_seq_contains_after_push(s, value, x);
            }
            assert(s.push(value).to_set() =~= s.to_set().insert(value));
        },
        None => {},
    }
}

}
