use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, x: A)
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
        (s + t).push(x).to_set() == (s.to_set() + t.to_set()).insert(x),
{
}

pub fn append_value(v: &mut Vec<u64>, value: u64)
    ensures
        v@.to_set() == old(v)@.to_set().insert(value),
{
    let ghost before = v@;
    v.push(value);
    proof {
        lemma_to_set_distributes_over_addition(Seq::<u64>::empty(), before, value);
        assert(Seq::<u64>::empty() + before =~= before);
        assert(Seq::<u64>::empty().to_set() =~= Set::<u64>::empty());
    }
}

} // verus!
