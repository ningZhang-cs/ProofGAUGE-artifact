use vstd::prelude::*;

fn main() {}

verus!{

/* Seq::filter is an opaque function and needs to be revealed */

pub proof fn commutativity_of_seq_map_and_filter<A, B>(s: Seq<A>, pred: spec_fn(A) -> bool, pred_on_mapped: spec_fn(B) -> bool, map: spec_fn(A) -> B)
    // ensure filter on original sequence is identical to filter on mapped sequence
    requires forall |i: int| 0 <= i < s.len() ==> #[trigger] pred(s[i]) == #[trigger] pred_on_mapped(map(s[i])),
    ensures
        s.map_values(map).filter(pred_on_mapped) == s.filter(pred).map_values(map),
        s.map_values(map).filter(pred_on_mapped).len() <= s.len(),
{
    map_filter_induction(s, pred, pred_on_mapped, map);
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

// Map the input by incrementing it, then retain mapped values at most cutoff.
pub fn increment_and_filter(x: u64, cutoff: u64) -> (result: Option<u64>)
    requires x < u64::MAX,
    ensures
        match result {
            Some(y) => y == x + 1 && y <= cutoff,
            None => x + 1 > cutoff,
        },
        (match result { Some(y) => seq![y], None => Seq::<u64>::empty() })
            == seq![x].filter(|v: u64| v + 1 <= cutoff).map_values(|v: u64| (v + 1) as u64),
{
    let y = x + 1;
    proof {
        reveal(Seq::filter);
        let pred = |v: u64| v + 1 <= cutoff;
        assert(seq![x].drop_last() =~= Seq::<u64>::empty());
        assert(Seq::<u64>::empty().filter(pred) =~= Seq::<u64>::empty());
        let filtered = seq![x].filter(pred);
        if y <= cutoff {
            assert(filtered =~= seq![x]);
            assert(filtered.map_values(|v: u64| (v + 1) as u64) =~= seq![y]);
        } else {
            assert(filtered =~= Seq::<u64>::empty());
            assert(filtered.map_values(|v: u64| (v + 1) as u64) =~= Seq::<u64>::empty());
        }
    }
    if y <= cutoff { Some(y) } else { None }
}

}
