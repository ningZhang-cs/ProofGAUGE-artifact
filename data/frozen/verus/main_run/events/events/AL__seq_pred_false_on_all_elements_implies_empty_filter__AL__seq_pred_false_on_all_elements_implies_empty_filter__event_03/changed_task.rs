use vstd::prelude::*;

fn main() {}

verus!{

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool, exempt: Option<int>)
    requires forall |i: int| 0 <= i < s.len() && Some(i) != exempt ==> !pred(#[trigger] s[i]),
    ensures s.filter(pred).len() <= 1,
{
    reveal(Seq::filter);
}

}
