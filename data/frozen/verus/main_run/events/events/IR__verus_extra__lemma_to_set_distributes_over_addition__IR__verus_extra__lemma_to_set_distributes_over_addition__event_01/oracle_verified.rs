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

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, u: Seq<A>)
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
        (s + t + u).to_set() == (s.to_set() + t.to_set()) + u.to_set(),
{
    union_two(s, t);
    union_two(s + t, u);
}

} // verus!
