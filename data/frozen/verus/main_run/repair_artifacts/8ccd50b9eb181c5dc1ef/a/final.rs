use vstd::prelude::*;

fn main() {}

verus!{

/* Seq::filter is an opaque function and needs to be revealed */

pub proof fn commutativity_of_seq_map_and_filter<A, B>(s: Seq<A>, pred: spec_fn(A) -> bool, pred_on_mapped: spec_fn(B) -> bool, map: spec_fn(A) -> B)
    // ensure filter on original sequence is identical to filter on mapped sequence
    requires forall |i: int| 0 <= i < s.len() ==> #[trigger] pred(s[i]) == #[trigger] pred_on_mapped(map(s[i])),
    ensures s.map_values(map).filter(pred_on_mapped) == s.filter(pred).map_values(map),
        s.filter_map(|x: A| if pred(x) { Some(map(x)) } else { None }) == s.filter(pred).map_values(map),
{
    map_filter_induction(s, pred, pred_on_mapped, map);
    fused_induction(s, pred, map);
}

proof fn fused_induction<A, B>(s: Seq<A>, pred: spec_fn(A) -> bool, map: spec_fn(A) -> B)
    ensures s.filter_map(|x: A| if pred(x) { Some(map(x)) } else { None }) == s.filter(pred).map_values(map),
    decreases s.len(),
{
    reveal(Seq::filter);
    reveal(Seq::filter_map);
    if s.len() == 0 {
        assert(s =~= Seq::<A>::empty());
    } else {
        let tail = s.drop_last();
        fused_induction(tail, pred, map);
        if pred(s.last()) {
            assert(tail.filter(pred).push(s.last()).map_values(map) =~= tail.filter(pred).map_values(map).push(map(s.last())));
        }
    }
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
