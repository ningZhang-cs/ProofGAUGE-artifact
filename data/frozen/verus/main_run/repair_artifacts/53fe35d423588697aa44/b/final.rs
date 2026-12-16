use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn seq_filter_is_a_subset_of_original_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        forall |e: A| s.filter(pred).contains(e) ==> #[trigger] s.contains(e),
        forall |i: int| 0 <= i < s.filter(pred).len() ==> s.contains(#[trigger] s.filter(pred)[i]), 
{ unimplemented!() }

pub open spec fn all_satisfy<A>(s: Seq<A>, pred: spec_fn(A) -> bool) -> bool {
    forall |i: int| 0 <= i < s.len() ==> pred(s[i])
}

pub proof fn true_pred_on_seq_implies_true_pred_on_filtered_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool, filter_pred: spec_fn(A) -> bool)
    requires all_satisfy(s, pred),
    ensures all_satisfy(s.filter(filter_pred), pred)
{
    assert forall |e: A| s.filter(filter_pred).contains(e) implies pred(e) by {
        s.lemma_filter_contains_rev(filter_pred, e);
    }
    assert forall |i: int| 0 <= i < s.filter(filter_pred).len() implies pred(s.filter(filter_pred)[i]) by {
        assert(s.filter(filter_pred).contains(s.filter(filter_pred)[i]));
    }
}

}
