use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i])),
        (exists |obj: A| #[trigger] s.contains(obj) && pred(obj)) <==> (exists |i: int| 0 <= i < s.len() && pred(s[i])),
{
    assert((forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) ==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))) by {
        if forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj) {
            assert forall |i: int| 0 <= i < s.len() implies pred(s[i]) by {
                assert(s.contains(s[i]));
            }
        }
    }
    assert((forall |i: int| 0 <= i < s.len() ==> pred(s[i])) ==> (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj))) by {
        if forall |i: int| 0 <= i < s.len() ==> pred(s[i]) {
            assert forall |obj: A| #[trigger] s.contains(obj) implies pred(obj) by {
                let i = choose |i: int| 0 <= i < s.len() && s[i] == obj;
                assert(pred(s[i]));
            }
        }
    }
    if exists |obj: A| #[trigger] s.contains(obj) && pred(obj) {
        let obj = choose |obj: A| #[trigger] s.contains(obj) && pred(obj);
        let i = choose |i: int| 0 <= i < s.len() && s[i] == obj;
        assert(exists |i: int| 0 <= i < s.len() && pred(s[i]));
    }
    if exists |i: int| 0 <= i < s.len() && pred(s[i]) {
        let i = choose |i: int| 0 <= i < s.len() && pred(s[i]);
        assert(s.contains(s[i]));
        assert(exists |obj: A| #[trigger] s.contains(obj) && pred(obj));
    }

}

}
