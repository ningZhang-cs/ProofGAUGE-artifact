use vstd::prelude::*;

fn main() {}

verus!{

proof fn max_of_set(s: Set<nat>) -> (r: Option<nat>)
    requires
        s.finite(),
    ensures
        r.is_none() <==> s.len() == 0,
        r.is_some() ==> s.contains(r.unwrap()),
        r.is_some() ==> (forall|x: nat| #[trigger] s.contains(x) ==> x <= r.unwrap()),
{
    arbitrary() // TODO - replace with correct return value and proof
}

}
