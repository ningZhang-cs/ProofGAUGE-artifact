use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, split: int)
    requires
        0 <= split <= (s + t).len(),
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
        (s + t).to_set() == (s + t).subrange(0, split).to_set()
            + (s + t).subrange(split, (s + t).len() as int).to_set(),
{
    vstd::seq_lib::seq_to_set_distributes_over_add(s, t);
}

} // verus!
