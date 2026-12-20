use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn map_values_weakens_no_duplicates<A, B>(s: Seq<A>, map: spec_fn(A) -> B)
    requires s.map_values(map).no_duplicates()
    ensures s.no_duplicates()
{
    let mapped = s.map_values(map);
    assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i] != s[j] by {
        assert(mapped.len() == s.len());
        assert(mapped[i] == map(s[i]));
        assert(mapped[j] == map(s[j]));
        assert(mapped[i] != mapped[j]);
    }
}

}
