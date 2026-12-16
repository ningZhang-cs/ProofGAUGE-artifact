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
    if s.len() > 0 {
        let rest = s.drop_last();
        assert forall |i: int| 0 <= i < rest.len() implies #[trigger] pred(rest[i]) == #[trigger] pred_on_mapped(map(rest[i])) by {
            assert(rest[i] == s[i]);
        }
        map_filter_induction(rest, pred, pred_on_mapped, map);
        assert(s.map_values(map).drop_last() =~= rest.map_values(map));
        assert(s.map_values(map).last() == map(s.last()));
        assert(pred(s.last()) == pred_on_mapped(map(s.last())));
        rest.filter(pred).lemma_push_map_commute(map, s.last());
    } else {
        assert(s.map_values(map) =~= Seq::<B>::empty());
        assert(s.filter(pred).map_values(map) =~= Seq::<B>::empty());
    }
}
}
