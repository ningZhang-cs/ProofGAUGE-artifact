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
    assert((forall |obj: A| #[trigger] element_set(s).contains(obj) ==> pred(obj)) ==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))) by {
        if forall |obj: A| #[trigger] element_set(s).contains(obj) ==> pred(obj) {
            assert forall |i: int| 0 <= i < s.len() implies pred(s[i]) by {
                assert(s.contains(s[i]));
                assert(element_set(s).contains(s[i]));
            }
        }
    }
    assert((forall |i: int| 0 <= i < s.len() ==> pred(s[i])) ==> (forall |obj: A| #[trigger] element_set(s).contains(obj) ==> pred(obj))) by {
        if forall |i: int| 0 <= i < s.len() ==> pred(s[i]) {
            assert forall |obj: A| #[trigger] element_set(s).contains(obj) implies pred(obj) by {
                assert(s.contains(obj));
                let i = choose |i: int| 0 <= i < s.len() && s[i] == obj;
                assert(pred(s[i]));
            }
        }
    }
}

}
