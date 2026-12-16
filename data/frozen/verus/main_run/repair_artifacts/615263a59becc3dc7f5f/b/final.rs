use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn seq_filter_is_a_subset_of_original_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        forall |e: A| s.filter(pred).contains(e) ==> #[trigger] s.contains(e),
        forall |i: int| 0 <= i < s.filter(pred).len() ==> s.contains(#[trigger] s.filter(pred)[i]), 
{ unimplemented!() }

proof fn filter_all_identity<A>(s: Seq<A>, p: spec_fn(A) -> bool)
    requires forall |e: A| s.contains(e) ==> p(e),
    ensures s.filter(p) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall |e: A| t.contains(e) implies p(e) by {
            assert(s.contains(e));
        }
        filter_all_identity(t, p);
        assert(s.contains(s.last()));
    }
    reveal(Seq::filter);
}

pub proof fn true_pred_on_seq_implies_true_pred_on_filtered_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool, filter_pred: spec_fn(A) -> bool)
    requires forall |e: A| s.contains(e) ==> pred(e),
    ensures
        forall |e: A| s.filter(filter_pred).contains(e) ==> pred(e),
        forall |e: A| s.filter(filter_pred).contains(e) ==> filter_pred(e),
        forall |e: A| #[trigger] s.contains(e) && filter_pred(e) ==> s.filter(filter_pred).contains(e),
        (forall |e: A| s.contains(e) ==> filter_pred(e)) ==> s.filter(filter_pred) == s
{
    if forall |e: A| s.contains(e) ==> filter_pred(e) {
        filter_all_identity(s, filter_pred);
    }
    assert forall |e: A| s.filter(filter_pred).contains(e) implies pred(e) by {
        s.lemma_filter_contains_rev(filter_pred, e);
    }
}

}
