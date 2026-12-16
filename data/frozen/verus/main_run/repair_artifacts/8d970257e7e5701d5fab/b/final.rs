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
    let mapped = window.map_values(map);
    assert forall|i: int, j: int| 0 <= i < window.len() && 0 <= j < window.len() && i != j implies window[i] != window[j] by {
        assert(mapped.len() == window.len());
        assert(mapped[i] == map(window[i]));
        assert(mapped[j] == map(window[j]));
        assert(mapped[i] != mapped[j]);
    }
}

}
