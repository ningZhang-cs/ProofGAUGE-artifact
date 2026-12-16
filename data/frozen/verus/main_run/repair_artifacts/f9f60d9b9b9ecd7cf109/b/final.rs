use vstd::prelude::*;

fn main() {}

verus!{


pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures
        s.push(e).to_set() == s.to_set().insert(e),
        forall |next: A| s.push(e).push(next).to_set() == s.to_set().insert(e).insert(next),
{
    assert forall|x: A| s.push(e).to_set().contains(x) == s.to_set().insert(e).contains(x) by {
        vstd::seq_lib::lemma_seq_contains_after_push(s, e, x);
    }
    assert(s.push(e).to_set() =~= s.to_set().insert(e));
    assert forall |next: A| s.push(e).push(next).to_set() == s.to_set().insert(e).insert(next) by {
        assert forall |x: A| s.push(e).push(next).to_set().contains(x)
            == s.push(e).to_set().insert(next).contains(x) by {
            vstd::seq_lib::lemma_seq_contains_after_push(s.push(e), next, x);
        }
        assert(s.push(e).push(next).to_set() =~= s.push(e).to_set().insert(next));
    }
}

}
