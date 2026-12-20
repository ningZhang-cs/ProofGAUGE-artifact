use vstd::prelude::*;
use vstd::slice::slice_index_get;

fn main() {}

verus!{

// File: src/utils.rs
/// Helper function to splice a sequence of bytes into another sequence of bytes.
pub open spec fn seq_splice(data: Seq<u8>, pos: usize, v: Seq<u8>) -> Seq<u8>
    recommends
        pos + v.len() <= data.len(),
{
    data.take(pos as int) + v + data.skip(pos + v.len() as int)
}

/// Helper function to set a range of bytes in a vector.
pub fn set_range<'a>(data: &mut Vec<u8>, i: usize, input: &[u8])
    requires
        0 <= i + input@.len() <= old(data)@.len() <= usize::MAX,
    ensures
        data@.len() == old(data)@.len()
        && data@ == seq_splice(old(data)@, i, input@),
{
    // data[i..i + input.len()].copy_from_slice(input);
    let mut j = input.len();
    while j > 0
        invariant
            j <= input@.len(),
            i + input@.len() <= old(data)@.len(),
            old(data)@.len() <= usize::MAX,
            data@.len() == old(data)@.len(),
            forall|k: int| 0 <= k < i + j ==> data@[k] == old(data)@[k],
            forall|k: int| j <= k < input@.len() ==> data@[(i as int) + k] == input@[k],
            forall|k: int| i + input@.len() <= k < data@.len() ==> data@[k] == old(data)@[k],
        decreases j,
    {
        j = j - 1;
        data.set(i + j, *slice_index_get(input, j));
    }
    assert(data@ == seq_splice(old(data)@, i, input@)) by {
        assert forall|k: int| 0 <= k < data@.len() implies
            #[trigger] data@[k] == seq_splice(old(data)@, i, input@)[k] by {
        }
    }
}


}
