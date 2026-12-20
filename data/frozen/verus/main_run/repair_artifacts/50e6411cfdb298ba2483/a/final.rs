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
    map_filter_induction(bounded_prefix(s, count), pred, pred_on_mapped, map);
}

proof fn map_filter_induction<A, B>(s: Seq<A>, pred: spec_fn(A) -> bool, pred_on_mapped: spec_fn(B) -> bool, map: spec_fn(A) -> B)
    requires forall |i: int| 0 <= i < s.len() ==> #[trigger] pred(s[i]) == #[trigger] pred_on_mapped(map(s[i])),
    ensures s.map_values(map).filter(pred_on_mapped) == s.filter(pred).map_values(map),
    decreases s.len(),
{
    reveal(Seq::filter);
    let mapped = s.map_values(map);
    if s.len() == 0 {
        assert(mapped =~= Seq::<B>::empty());
        assert(s =~= Seq::<A>::empty());
    } else {
        let tail = s.drop_last();
        assert(mapped.drop_last() =~= tail.map_values(map));
        assert(mapped.last() == map(s.last()));
        assert forall |i: int| 0 <= i < tail.len() implies pred(tail[i]) == pred_on_mapped(map(tail[i])) by {
            assert(tail[i] == s[i]);
        }
        map_filter_induction(tail, pred, pred_on_mapped, map);
        if pred(s.last()) {
            assert(tail.filter(pred).push(s.last()).map_values(map) =~= tail.filter(pred).map_values(map).push(map(s.last())));
        }
    }
}
}
