use vstd::prelude::*;
fn main() {}
verus!{
fn max_of_set(values: &Vec<u64>) -> (r: u64)
    requires values.len() > 0,
    ensures
        forall|i: int| 0 <= i < values.len() ==> values[i] <= r,
        exists|i: int| 0 <= i < values.len() && values[i] == r,
{
    let mut result = values[0];
    let mut i: usize = 1;
    while i < values.len()
        invariant
            1 <= i <= values.len(),
            forall|j: int| 0 <= j < i ==> values[j] <= result,
            exists|j: int| 0 <= j < i && values[j] == result,
        decreases values.len() - i,
    {
        if values[i] > result { result = values[i]; }
        i += 1;
    }
    result
}
}
