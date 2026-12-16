use vstd::prelude::*;
use vstd::slice::slice_index_get;

fn main() {}

verus!{

/// ASCII-only case normalization; non-uppercase bytes are unchanged.
pub open spec fn folded(b: u8) -> u8 {
    if 65 <= b && b <= 90 { (b + 32) as u8 } else { b }
}

pub fn fold_byte(b: u8) -> (r: u8)
    ensures r == folded(b),
{
    if 65 <= b && b <= 90 { b + 32 } else { b }
}

/// Compare slices using ASCII case-insensitive byte matching.
pub fn compare_slice(x: &[u8], y: &[u8]) -> (res: bool)
    ensures res == (x.len() == y.len() &&
        forall|j: int| 0 <= j < x.len() ==> folded(x@[j]) == folded(y@[j])),
{
    if x.len() != y.len() { return false; }
    for i in iter: 0..x.len()
        invariant
            x@.len() == y@.len(),
            iter.end == x@.len(),
            forall|j: int| 0 <= j < i ==> folded(x@[j]) == folded(y@[j]),
    {
        if fold_byte(*slice_index_get(x, i)) != fold_byte(*slice_index_get(y, i)) {
            return false;
        }
    }
    true
}

}
