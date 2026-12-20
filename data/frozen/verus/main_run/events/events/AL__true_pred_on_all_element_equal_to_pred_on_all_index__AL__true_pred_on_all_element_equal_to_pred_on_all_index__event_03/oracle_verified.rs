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
    if forall |i: int| lo <= i < hi ==> pred(s[i]) {
        assert forall |obj: A| #[trigger] window.contains(obj) implies pred(obj) by {
            let j = choose |j: int| 0 <= j < window.len() && window[j] == obj;
            assert(window[j] == s[lo + j]);
        }
    }
    if forall |obj: A| #[trigger] window.contains(obj) ==> pred(obj) {
        assert forall |i: int| lo <= i < hi implies pred(s[i]) by {
            assert(window[i - lo] == s[i]);
            assert(window.contains(window[i - lo]));
        }
    }
}

}
