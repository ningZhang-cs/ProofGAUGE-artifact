use vstd::prelude::*;
fn main() {}
verus! {

proof fn union_two<A>(s: Seq<A>, t: Seq<A>)
 ensures (s + t).to_set() == s.to_set() + t.to_set()
{
 reveal(Seq::to_set);
 reveal(Seq::contains);
 assert forall|a: A| (s+t).to_set().contains(a) == (s.to_set()+t.to_set()).contains(a) by {
  if (s+t).contains(a) {
   let i = choose|i: int| 0 <= i < (s+t).len() && (s+t)[i] == a;
   if i < s.len() { assert(s[i] == a); } else { assert(t[i-s.len()] == a); }
  }
  if s.contains(a) {
   let i = choose|i: int| 0 <= i < s.len() && s[i] == a;
   assert((s+t)[i] == a);
  }
  if t.contains(a) {
   let i = choose|i: int| 0 <= i < t.len() && t[i] == a;
   assert((s+t)[i+s.len()] == a);
  }
 }
 assert((s+t).to_set() =~= s.to_set()+t.to_set());
}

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
    union_two(s, t);
    reveal(Seq::to_set);
    reveal(Seq::contains);
    assert(sequence_elements(s, 0, s.len() as int) =~= s.to_set());
    assert(sequence_elements(t, 0, t.len() as int) =~= t.to_set());
    assert(sequence_elements(s + t, 0, (s + t).len() as int) =~= (s + t).to_set());
    assert(sequence_elements(s + t, 0, (s + t).len() as int) =~=
        sequence_elements(s + t, 0, cut) + sequence_elements(s + t, cut, (s + t).len() as int));
}

} // verus!
