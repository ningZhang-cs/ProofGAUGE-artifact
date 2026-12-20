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

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool, exempt: Option<int>)
    requires forall |i: int| 0 <= i < s.len() && Some(i) != exempt ==> !pred(#[trigger] s[i]),
    ensures s.filter(pred).len() <= 1,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert forall |i: int| 0 <= i < s.drop_last().len() && Some(i) != exempt implies !pred(#[trigger] s.drop_last()[i]) by {
        }
        seq_pred_false_on_all_elements_implies_empty_filter(s.drop_last(), pred, exempt);
        if pred(s.last()) {
            assert(exempt == Some((s.len() - 1) as int));
            assert forall |e: A| s.drop_last().contains(e) implies !pred(e) by {
                let i = choose |i: int| 0 <= i < s.drop_last().len() && s.drop_last()[i] == e;
            }
            rejected_empty(s.drop_last(), pred);
        }
    }
}

}
