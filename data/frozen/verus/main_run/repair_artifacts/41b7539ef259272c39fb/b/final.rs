use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool, lo: int, hi: int)
    requires 0 <= lo <= hi <= s.len(),
    ensures
        (forall |obj: A| #[trigger] s.subrange(lo, hi).contains(obj) ==> pred(obj)) <==>
            (forall |i: int| lo <= i < hi ==> pred(s[i]))
{
    let window = s.subrange(lo, hi);
    assert((forall |obj: A| #[trigger] window.contains(obj) ==> pred(obj)) ==> (forall |i: int| lo <= i < hi ==> pred(s[i]))) by {
        if forall |obj: A| #[trigger] window.contains(obj) ==> pred(obj) {
            assert forall |i: int| lo <= i < hi implies pred(s[i]) by {
                assert(window[i - lo] == s[i]);
                assert(window.contains(s[i]));
            }
        }
    }
    assert((forall |i: int| lo <= i < hi ==> pred(s[i])) ==> (forall |obj: A| #[trigger] window.contains(obj) ==> pred(obj))) by {
        if forall |i: int| lo <= i < hi ==> pred(s[i]) {
            assert forall |obj: A| #[trigger] window.contains(obj) implies pred(obj) by {
                let i = choose |i: int| 0 <= i < window.len() && window[i] == obj;
                assert(window[i] == s[lo + i]);
                assert(pred(s[lo + i]));
            }
        }
    }
}

}
