use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn seq_support<A>(s: Seq<A>) -> Set<A> {
    Set::new(|x: A| exists|i: int| 0 <= i < s.len() && s[i] == x)
}

pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures
        seq_support(s.push(e)) == seq_support(s).insert(e),
        s.push(e)[s.len() as int] == e,
{
    assert forall|x: A| s.push(e).to_set().contains(x) == s.to_set().insert(e).contains(x) by {
        vstd::seq_lib::lemma_seq_contains_after_push(s, e, x);
    }
    assert(s.push(e).to_set() =~= s.to_set().insert(e));
}

}
