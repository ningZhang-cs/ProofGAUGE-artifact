use vstd::prelude::*;

fn main() {}

verus!{

proof fn rejected_empty<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |e: A| #![auto] s.contains(e) ==> !pred(e),
    ensures s.filter(pred).len() == 0,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert forall |e: A| s.drop_last().contains(e) implies !pred(e) by {
            assert(s.contains(e));
        }
        rejected_empty(s.drop_last(), pred);
        assert(s.contains(s.last()));
    }
}

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |e: A| #![auto] s.contains(e) ==> !pred(e),
    ensures
        s.filter(pred).len() == 0,
        forall |i: int| 0 <= i <= s.len() ==> #[trigger] s.take(i).filter(pred).len() == 0,
{
    rejected_empty(s, pred);
    assert forall |i: int| 0 <= i <= s.len() implies #[trigger] s.take(i).filter(pred).len() == 0 by {
        assert forall |e: A| s.take(i).contains(e) implies !pred(e) by {
            assert(s.contains(e));
        }
        rejected_empty(s.take(i), pred);
    }
}

}
