use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn seq_filter_is_a_subset_of_original_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        forall |e: A| s.filter(pred).contains(e) ==> #[trigger] s.contains(e),
        forall |i: int| 0 <= i < s.filter(pred).len() ==> s.contains(#[trigger] s.filter(pred)[i]), 
{ unimplemented!() }

pub open spec fn retained_under_limit(s: Seq<u64>, limit: u64) -> Seq<u64> {
    s.filter(|x: u64| x <= limit)
}

pub fn retain_under_limit(value: u64, limit: u64) -> (keep: bool)
    ensures keep == (value <= limit)
{
    value <= limit
}

pub proof fn true_pred_on_seq_implies_true_pred_on_filtered_seq(s: Seq<u64>, pred: spec_fn(u64) -> bool, limit: u64)
    requires forall |e: u64| s.contains(e) ==> pred(e),
    ensures forall |e: u64| #[trigger] retained_under_limit(s, limit).contains(e) ==> pred(e) && e <= limit
{
    assert forall |e: u64| retained_under_limit(s, limit).contains(e) implies pred(e) && e <= limit by {
        s.lemma_filter_contains_rev(|x: u64| x <= limit, e);
    }
}

}
