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

/// Number of input bytes that fit from the starting offset.
pub open spec fn fitting_len(data_len: nat, i: int, input_len: nat) -> int {
    if input_len <= data_len - i { input_len as int } else { data_len - i }
}

/// Copy as many input bytes as fit in the vector from the starting offset.
pub fn set_range<'a>(data: &mut Vec<u8>, i: usize, input: &[u8])
    requires
        0 <= i <= old(data)@.len() <= usize::MAX,
    ensures
        data@.len() == old(data)@.len()
        && data@ == seq_splice(old(data)@, i, input@.take(fitting_len(old(data)@.len(), i as int, input@.len()))),
{
    let mut j = 0;
    while j < input.len() && j < data.len() - i
        invariant
            i <= old(data)@.len() <= usize::MAX,
            data@.len() == old(data)@.len(),
            j <= input@.len(),
            i + j <= data@.len(),
            forall|k: int| 0 <= k < i ==> data@[k] == old(data)@[k],
            forall|k: int| 0 <= k < j ==> data@[(i as int) + k] == input@[k],
            forall|k: int| i + j <= k < data@.len() ==> data@[k] == old(data)@[k],
        decreases input@.len() - j,
    {
        data.set(i + j, *slice_index_get(input, j));
        j = j + 1;
    }
    assert(j as int == fitting_len(old(data)@.len(), i as int, input@.len()));
    assert(data@ == seq_splice(old(data)@, i, input@.take(fitting_len(old(data)@.len(), i as int, input@.len())))) by {
        assert forall|k: int| 0 <= k < data@.len() implies
            #[trigger] data@[k] == seq_splice(old(data)@, i, input@.take(fitting_len(old(data)@.len(), i as int, input@.len())))[k] by {
        }
    }
}


}
