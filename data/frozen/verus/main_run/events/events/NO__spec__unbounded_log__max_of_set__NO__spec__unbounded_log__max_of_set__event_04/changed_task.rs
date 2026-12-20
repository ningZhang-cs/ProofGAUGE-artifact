use vstd::prelude::*;

fn main() {}

verus!{

proof fn max_of_set(s: Seq<nat>) -> (r: nat)
    ensures
        forall|i: int| 0 <= i < s.len() ==> s[i] <= r,
{
    arbitrary() // TODO - replace with correct return value and proof
}

}
