use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn map_values_weakens_no_duplicates<A, B>(s: Seq<A>, map: spec_fn(A) -> B)
    ensures
        s.map_values(map).no_duplicates() ==> s.no_duplicates(),
        (s.no_duplicates() && (forall|x: A, y: A| #[trigger] map(x) == #[trigger] map(y) ==> x == y))
            ==> s.map_values(map).no_duplicates(),
{
    if s.map_values(map).no_duplicates() {
        assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i] != s[j] by {
            assert(s.map_values(map).len() == s.len());
            assert(s.map_values(map)[i] == map(s[i]));
            assert(s.map_values(map)[j] == map(s[j]));
            assert(s.map_values(map)[i] != s.map_values(map)[j]);
        }
    }
    if s.no_duplicates() && (forall|x: A, y: A| #[trigger] map(x) == #[trigger] map(y) ==> x == y) {
        assert(s.map_values(map).len() == s.len());
        assert forall|i: int, j: int| 0 <= i < s.map_values(map).len() && 0 <= j < s.map_values(map).len() && i != j implies s.map_values(map)[i] != s.map_values(map)[j] by {
            assert(s.map_values(map)[i] == map(s[i]));
            assert(s.map_values(map)[j] == map(s[j]));
            assert(s[i] != s[j]);
        }
    }
}

}
