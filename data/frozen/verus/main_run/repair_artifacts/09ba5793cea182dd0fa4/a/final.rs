use vstd::prelude::*;
use vstd::slice::slice_index_get;

fn main() {}

verus!{

// File: src/utils.rs
/// Compare the first `count` bytes of two slices. Returns false if either
/// slice is shorter than `count`; an empty prefix compares equal.
pub fn compare_slice<'a, 'b>(x: &'a [u8], y: &'a [u8], count: usize) -> (res: bool)
    ensures
        res == (count <= x@.len() && count <= y@.len()
            && x@.take(count as int) =~= y@.take(count as int)),
{
    if count > x.len() || count > y.len() {
        return false;
    }
    for i in 0..count
        invariant
            count <= x@.len(),
            count <= y@.len(),
            forall|j: int| 0 <= j < i ==> x@[j] == y@[j],
    {
        if slice_index_get(x, i) != slice_index_get(y, i) {
            assert(x@.take(count as int)[i as int] != y@.take(count as int)[i as int]);
            assert(!(x@.take(count as int) =~= y@.take(count as int)));
            return false;
        }
    }
    true
}


}
