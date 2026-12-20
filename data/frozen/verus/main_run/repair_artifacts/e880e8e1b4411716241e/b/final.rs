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
        reveal_with_fuel(Seq::filter, 2);
        let p = |v: u64| v + 1 <= cutoff;
        let f = |v: u64| (v + 1) as u64;
        if y <= cutoff {
            assert(seq![x].filter(p) =~= seq![x]);
            assert(seq![x].filter(p).map_values(f) =~= seq![y]);
        } else {
            assert(seq![x].filter(p) =~= Seq::<u64>::empty());
            assert(seq![x].filter(p).map_values(f) =~= Seq::<u64>::empty());
        }
    }
    if y <= cutoff { Some(y) } else { None }
}

}
