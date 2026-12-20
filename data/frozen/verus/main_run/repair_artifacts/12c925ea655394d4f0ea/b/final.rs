use vstd::prelude::*;
use vstd::slice::slice_index_get;

fn main() {}

verus!{

// File: src/utils.rs
/// Compare the first n bytes, regardless of the remaining suffixes.
pub fn compare_slice(x: &[u8], y: &[u8], n: usize) -> (res: bool)
    requires n <= x.len(), n <= y.len(),
    ensures res == (x@.take(n as int) =~= y@.take(n as int)),
{
    for i in iter: 0..n
        invariant
            iter.end == n,
            n <= x@.len(), n <= y@.len(),
            forall|j: int| 0 <= j < i ==> x@[j] == y@[j],
    {
        if slice_index_get(x, i) != slice_index_get(y, i) {
            assert(x@.take(n as int)[i as int] != y@.take(n as int)[i as int]);
            return false;
        }
    }
    assert(x@.take(n as int) =~= y@.take(n as int));
    true
}

}
