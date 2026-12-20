use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn map_values_weakens_no_duplicates<A, B>(s: Seq<A>, map: spec_fn(A) -> B)
    ensures
        s.map_values(map).no_duplicates() ==> s.no_duplicates(),
        (s.no_duplicates() && (forall|x: A, y: A| #[trigger] map(x) == #[trigger] map(y) ==> x == y))
            ==> s.map_values(map).no_duplicates(),
{
}

}
