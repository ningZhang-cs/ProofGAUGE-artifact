use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn map_values_weakens_no_duplicates<A, B>(s: Seq<A>, map: spec_fn(A) -> B, start: int, end: int)
    requires
        0 <= start <= end <= s.len(),
        s.subrange(start, end).map_values(map).no_duplicates(),
    ensures s.subrange(start, end).no_duplicates(),
{
    assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i] != s[j] by {
        assert(s.map_values(map).len() == s.len());
        assert(s.map_values(map)[i] == map(s[i]));
        assert(s.map_values(map)[j] == map(s[j]));
        assert(s.map_values(map)[i] != s.map_values(map)[j]);
    }
}

}
