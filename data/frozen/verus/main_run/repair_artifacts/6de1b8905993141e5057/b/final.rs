use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn map_values_weakens_no_duplicates<A, B>(s: Seq<A>, map: spec_fn(A) -> B)
    ensures
        s.map_values(map).no_duplicates() ==> s.no_duplicates(),
        (s.no_duplicates() && (forall|x: A, y: A| #[trigger] map(x) == #[trigger] map(y) ==> x == y))
            ==> s.map_values(map).no_duplicates(),
{
    let mapped = s.map_values(map);
    if mapped.no_duplicates() {
        assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i] != s[j] by {
            assert(mapped.len() == s.len());
            assert(mapped[i] == map(s[i]));
            assert(mapped[j] == map(s[j]));
            assert(mapped[i] != mapped[j]);
        }
    }
    if s.no_duplicates() && (forall|x: A, y: A| #[trigger] map(x) == #[trigger] map(y) ==> x == y) {
        assert forall|i: int, j: int| 0 <= i < mapped.len() && 0 <= j < mapped.len() && i != j implies mapped[i] != mapped[j] by {
            assert(mapped.len() == s.len());
            assert(mapped[i] == map(s[i]));
            assert(mapped[j] == map(s[j]));
            assert(s[i] != s[j]);
        }
    }
}

}
