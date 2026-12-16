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

pub proof fn lemma_to_set_distributes_over_addition<A>(s: Seq<A>, t: Seq<A>, x: A)
    ensures
        (s + t).to_set() == s.to_set() + t.to_set(),
        (s + t).push(x).to_set() == (s.to_set() + t.to_set()).insert(x),
{
    union_two(s, t);
    assert((s + t).push(x) =~= (s + t) + seq![x]);
    union_two(s + t, seq![x]);
    reveal(Seq::to_set);
    reveal(Seq::contains);
    assert forall|a: A| #[trigger] seq![x].to_set().contains(a) <==> a == x by {
        if seq![x].contains(a) {
            let i = choose|i: int| 0 <= i < seq![x].len() && seq![x][i] == a;
            assert(i == 0);
        }
        if a == x { assert(seq![x][0] == a); }
    }
    assert(seq![x].to_set() =~= Set::<A>::empty().insert(x));
    assert(((s + t).to_set() + seq![x].to_set()) =~= (s.to_set() + t.to_set()).insert(x));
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
