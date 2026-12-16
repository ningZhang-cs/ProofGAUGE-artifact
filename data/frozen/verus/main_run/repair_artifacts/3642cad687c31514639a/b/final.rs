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
pub fn set_range<'a>(data: &mut Vec<u8>, i: usize, input: &[u8]) -> (written: usize)
    requires
        0 <= i + input@.len() <= old(data)@.len() <= usize::MAX,
    ensures
        written == input@.len(),
        data@.len() == old(data)@.len()
        && data@ == seq_splice(old(data)@, i, input@),
        forall|k: int| 0 <= k < input@.len() ==>
            data@[i as int + k] == input@[k],
        forall|k: int| 0 <= k < old(data)@.len()
            && (k < i as int || i as int + input@.len() <= k) ==>
            data@[k] == old(data)@[k],
{
    // data[i..i + input.len()].copy_from_slice(input);
    let mut j = 0;
    while j < input.len()
        invariant
            j <= input@.len(),
            i + input@.len() <= old(data)@.len(),
            old(data)@.len() <= usize::MAX,
            data@.len() == old(data)@.len(),
            forall|k: int| 0 <= k < i ==> data@[k] == old(data)@[k],
            forall|k: int| 0 <= k < j ==> data@[(i as int) + k] == input@[k],
            forall|k: int| i + j <= k < data@.len() ==> data@[k] == old(data)@[k],
        decreases input@.len() - j,
    {
        data.set(i + j, *slice_index_get(input, j));
        j = j + 1;
    }
    assert(data@ == seq_splice(old(data)@, i, input@)) by {
        assert forall|k: int| 0 <= k < data@.len() implies
            #[trigger] data@[k] == seq_splice(old(data)@, i, input@)[k] by {
        }
    }
    input.len()
}


}
