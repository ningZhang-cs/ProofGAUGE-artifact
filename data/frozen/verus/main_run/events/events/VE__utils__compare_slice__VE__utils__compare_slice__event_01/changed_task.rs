use vstd::prelude::*;
use vstd::slice::slice_index_get;

fn main() {}

verus!{

/// Compare the first n bytes, regardless of the remaining suffixes.
pub fn compare_slice(x: &[u8], y: &[u8], n: usize) -> (res: bool)
    requires n <= x.len(), n <= y.len(),
    ensures res == (x@.take(n as int) =~= y@.take(n as int)),
{
    for i in 0..n
    {
        if slice_index_get(x, i) != slice_index_get(y, i) {
            return false;
        }
    }
    true
}

}
