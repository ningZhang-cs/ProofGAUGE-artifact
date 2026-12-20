use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i])),
        forall |i: int| 0 <= i < s.len() ==> s.contains(s[i]),
{

}

// Report whether every measurement is nonnegative.
pub fn all_nonnegative(values: &Vec<i32>) -> (result: bool)
    ensures
        result <==> (forall |value: i32| #[trigger] values@.contains(value) ==> value >= 0),
{
    let mut i: usize = 0;
    while i < values.len()
        invariant
            i <= values.len(),
            forall |j: int| 0 <= j < i ==> values@[j] >= 0,
        decreases values.len() - i,
    {
        if values[i] < 0 {
            return false;
        }
        i = i + 1;
    }
    true
}

}
