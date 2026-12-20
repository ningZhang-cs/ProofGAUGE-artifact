use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, u: Seq<A>)
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
        (s + t + u).to_set() == (s.to_set() + t.to_set()) + u.to_set(),
{
    vstd::seq_lib::seq_to_set_distributes_over_add(s, t);
    vstd::seq_lib::seq_to_set_distributes_over_add(s + t, u);
}

} // verus!
