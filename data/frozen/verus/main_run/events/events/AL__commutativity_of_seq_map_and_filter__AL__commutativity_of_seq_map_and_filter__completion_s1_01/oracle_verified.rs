use vstd::prelude::*;

fn main() {}

verus!{

/* Seq::filter is an opaque function and needs to be revealed */

pub proof fn commutativity_of_seq_map_and_filter<A, B>(s: Seq<A>, pred: spec_fn(A) -> bool, pred_on_mapped: spec_fn(B) -> bool, map: spec_fn(A) -> B)
    // Matching predicates retain the same elements before and after mapping.
    requires forall |i: int| 0 <= i < s.len() ==> #[trigger] pred(s[i]) == #[trigger] pred_on_mapped(map(s[i])),
    ensures
        s.map_values(map).filter(pred_on_mapped) == s.filter(pred).map_values(map),
        s.map_values(map).filter(|b: B| !pred_on_mapped(b))
            == s.filter(|a: A| !pred(a)).map_values(map),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let t = s.drop_last();
        commutativity_of_seq_map_and_filter(t, pred, pred_on_mapped, map);
        assert(s.map_values(map).drop_last() =~= t.map_values(map));
        assert(s.map_values(map).last() == map(s.last()));
    }
}

}
