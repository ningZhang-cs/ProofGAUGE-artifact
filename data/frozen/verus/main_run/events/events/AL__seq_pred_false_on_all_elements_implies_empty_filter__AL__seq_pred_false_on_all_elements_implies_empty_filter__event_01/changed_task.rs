use vstd::prelude::*;

fn main() {}

verus!{

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |e: A| #![auto] s.contains(e) ==> !pred(e),
    ensures
        s.filter(pred).len() == 0,
        forall |i: int| 0 <= i <= s.len() ==> #[trigger] s.take(i).filter(pred).len() == 0,
{
    reveal(Seq::filter);
}

}
