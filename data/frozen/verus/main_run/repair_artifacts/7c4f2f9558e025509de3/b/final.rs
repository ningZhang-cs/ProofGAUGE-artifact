use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i])),
        forall |i: int| 0 <= i < s.len() ==> s.contains(s[i]),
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
}

// Report whether every measurement is nonnegative.
pub fn all_nonnegative(values: &Vec<i32>) -> (result: bool)
    ensures
        result <==> (forall |value: i32| #[trigger] values@.contains(value) ==> value >= 0),
{
    proof {
        true_pred_on_all_element_equal_to_pred_on_all_index(values@, |value: i32| value >= 0);
    }
    let mut i: usize = 0;
    while i < values.len()
        invariant
            i <= values.len(),
            forall |j: int| 0 <= j < i ==> values@[j] >= 0,
        decreases values.len() - i,
    {
        if values[i] < 0 {
            proof {
                true_pred_on_all_element_equal_to_pred_on_all_index(values@, |value: i32| value >= 0);
                assert(values@.contains(values@[i as int]));
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        true_pred_on_all_element_equal_to_pred_on_all_index(values@, |value: i32| value >= 0);
    }
    true
}

}
