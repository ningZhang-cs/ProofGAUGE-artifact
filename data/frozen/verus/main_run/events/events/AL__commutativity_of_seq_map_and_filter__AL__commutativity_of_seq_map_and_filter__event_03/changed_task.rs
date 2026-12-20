use vstd::prelude::*;
fn main() {}
verus! {
// Requests beyond the end use the entire sequence.
pub open spec fn bounded_prefix<A>(s: Seq<A>, count: nat) -> Seq<A> {
    s.take(if count <= s.len() { count as int } else { s.len() as int })
}
pub proof fn commutativity_of_seq_map_and_filter<A, B>(s: Seq<A>, count: nat, pred: spec_fn(A) -> bool, pred_on_mapped: spec_fn(B) -> bool, map: spec_fn(A) -> B)
    requires forall |i: int| 0 <= i < bounded_prefix(s, count).len() ==> #[trigger] pred(bounded_prefix(s, count)[i]) == #[trigger] pred_on_mapped(map(bounded_prefix(s, count)[i])),
    ensures bounded_prefix(s, count).map_values(map).filter(pred_on_mapped) == bounded_prefix(s, count).filter(pred).map_values(map),
{
    reveal(Seq::filter);
}
}
