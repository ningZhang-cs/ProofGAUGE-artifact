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
    reveal(Seq::filter);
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
    if y <= cutoff { Some(y) } else { None }
}

}
