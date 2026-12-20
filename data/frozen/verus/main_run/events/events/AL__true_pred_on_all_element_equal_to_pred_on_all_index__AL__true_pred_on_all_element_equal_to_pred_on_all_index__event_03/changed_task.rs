use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool, lo: int, hi: int)
    requires 0 <= lo <= hi <= s.len(),
    ensures
        (forall |obj: A| #[trigger] s.subrange(lo, hi).contains(obj) ==> pred(obj)) <==>
            (forall |i: int| lo <= i < hi ==> pred(s[i]))
{
}

}
