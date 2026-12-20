use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn sequence_elements<A>(s: Seq<A>, lo: int, hi: int) -> Set<A> {
    Set::new(|x: A| exists|i: int| 0 <= i < s.len() && lo <= i < hi && s[i] == x)
}

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, cut: int)
    requires
        0 <= cut <= (s + t).len(),
    ensures
        sequence_elements(s + t, 0, (s + t).len() as int)
            == sequence_elements(s, 0, s.len() as int) + sequence_elements(t, 0, t.len() as int),
        sequence_elements(s + t, 0, (s + t).len() as int)
            == sequence_elements(s + t, 0, cut) + sequence_elements(s + t, cut, (s + t).len() as int),
{
    vstd::seq_lib::seq_to_set_distributes_over_add(s, t);
}

} // verus!
