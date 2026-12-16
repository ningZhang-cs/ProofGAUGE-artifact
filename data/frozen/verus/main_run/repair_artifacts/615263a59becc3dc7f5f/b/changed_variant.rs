use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn seq_filter_is_a_subset_of_original_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        forall |e: A| s.filter(pred).contains(e) ==> #[trigger] s.contains(e),
        forall |i: int| 0 <= i < s.filter(pred).len() ==> s.contains(#[trigger] s.filter(pred)[i]), 
{ unimplemented!() }

pub proof fn true_pred_on_seq_implies_true_pred_on_filtered_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool, filter_pred: spec_fn(A) -> bool)
    requires forall |e: A| s.contains(e) ==> pred(e),
    ensures
        forall |e: A| s.filter(filter_pred).contains(e) ==> pred(e),
        forall |e: A| s.filter(filter_pred).contains(e) ==> filter_pred(e),
        forall |e: A| #[trigger] s.contains(e) && filter_pred(e) ==> s.filter(filter_pred).contains(e),
        (forall |e: A| s.contains(e) ==> filter_pred(e)) ==> s.filter(filter_pred) == s
{
    assert forall |e: A| s.filter(filter_pred).contains(e) implies pred(e) by {
        s.lemma_filter_contains_rev(filter_pred, e);
    }
}

}
