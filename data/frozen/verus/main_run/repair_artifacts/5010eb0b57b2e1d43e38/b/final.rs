use vstd::prelude::*;
use vstd::slice::slice_index_get;

fn main() {}

verus!{

// File: src/utils.rs
/// Return the first differing position, or the shorter length for a length mismatch.
pub fn compare_slice(x: &[u8], y: &[u8]) -> (res: Option<usize>)
    ensures
        match res {
            None => x@ =~= y@,
            Some(k) =>
                k <= x.len() && k <= y.len() &&
                (k == x.len() && k < y.len() || k == y.len() && k < x.len() ||
                 k < x.len() && k < y.len() && x@[k as int] != y@[k as int]) &&
                forall|j: int| 0 <= j < k ==> x@[j] == y@[j],
        },
{
    let n = if x.len() < y.len() { x.len() } else { y.len() };
    for i in iter: 0..n
        invariant
            n <= x.len(),
            n <= y.len(),
            n == x.len() || n == y.len(),
            iter.end == n,
            forall|j: int| 0 <= j < i ==> x@[j] == y@[j],
    {
        if slice_index_get(x, i) != slice_index_get(y, i) {
            return Some(i);
        }
    }
    if x.len() != y.len() { Some(n) } else { None }
}


}
