use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn map_values_weakens_no_duplicates<A, B>(s: Seq<A>, map: spec_fn(A) -> B, start: int, end: int)
    requires
        0 <= start <= end <= s.len(),
        s.subrange(start, end).map_values(map).no_duplicates(),
    ensures s.subrange(start, end).no_duplicates(),
{
    let window = s.subrange(start, end);
    assert forall|i: int, j: int| 0 <= i < window.len() && 0 <= j < window.len() && i != j implies window[i] != window[j] by {
        assert(window.map_values(map).len() == window.len());
        assert(window.map_values(map)[i] == map(window[i]));
        assert(window.map_values(map)[j] == map(window[j]));
        assert(window.map_values(map)[i] != window.map_values(map)[j]);
    }
}

}
