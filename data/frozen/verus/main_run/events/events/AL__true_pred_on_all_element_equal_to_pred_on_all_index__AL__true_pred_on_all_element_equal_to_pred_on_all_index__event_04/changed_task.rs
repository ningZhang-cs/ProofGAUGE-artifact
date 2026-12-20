use vstd::prelude::*;

fn main() {}

verus!{

pub open spec fn element_set<A>(s: Seq<A>) -> Set<A> {
    Set::new(|obj: A| s.contains(obj))
}

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] element_set(s).contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))
{
}

}
