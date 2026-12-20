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

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, split: int)
    requires
        0 <= split <= (s + t).len(),
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
        (s + t).to_set() == (s + t).subrange(0, split).to_set()
            + (s + t).subrange(split, (s + t).len() as int).to_set(),
{
    union_two(s, t);
    let joined = s + t;
    let left = joined.subrange(0, split);
    let right = joined.subrange(split, joined.len() as int);
    assert(left + right =~= joined);
    union_two(left, right);
}

} // verus!
