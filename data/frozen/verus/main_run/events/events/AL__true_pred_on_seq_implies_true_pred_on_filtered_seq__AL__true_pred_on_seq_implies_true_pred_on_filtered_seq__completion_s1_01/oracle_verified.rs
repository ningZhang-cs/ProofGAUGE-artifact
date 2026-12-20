use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn seq_filter_is_a_subset_of_original_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        forall |e: A| s.filter(pred).contains(e) ==> #[trigger] s.contains(e),
        forall |i: int| 0 <= i < s.filter(pred).len() ==> s.contains(#[trigger] s.filter(pred)[i]), 
{ unimplemented!() }

proof fn filter_all<A>(s: Seq<A>, p: spec_fn(A) -> bool)
    requires forall |e: A| s.contains(e) ==> p(e),
    ensures s.filter(p) == s,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert(s =~= s.drop_last().push(s.last()));
        assert forall |e: A| s.drop_last().contains(e) implies p(e) by {
            let i = choose |i: int| 0 <= i < s.drop_last().len() && s.drop_last()[i] == e;
            assert(s[i] == e);
            assert(s.contains(e));
        }
        assert(s.contains(s.last()));
        filter_all(s.drop_last(), p);
    } else {
        assert(s =~= Seq::<A>::empty());
    }
}

pub proof fn true_pred_on_seq_implies_true_pred_on_filtered_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool, filter_pred: spec_fn(A) -> bool)
    requires forall |e: A| s.contains(e) ==> pred(e),
    ensures
        forall |e: A| s.filter(filter_pred).contains(e) ==> pred(e),
        forall |e: A| s.filter(filter_pred).contains(e) ==> filter_pred(e),
        forall |e: A| #[trigger] s.contains(e) && filter_pred(e) ==> s.filter(filter_pred).contains(e),
        (forall |e: A| s.contains(e) ==> filter_pred(e)) ==> s.filter(filter_pred) == s
{
    seq_filter_is_a_subset_of_original_seq(s, filter_pred);
    if forall |e: A| s.contains(e) ==> filter_pred(e) {
        filter_all(s, filter_pred);
    }
}

}
