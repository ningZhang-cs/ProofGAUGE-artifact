use vstd::prelude::*;

fn main() {}

verus!{

proof fn max_of_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
        s.len() > 0 ==> s.contains(r),
        s.len() == 0 ==> r == 0,
{
    arbitrary() // TODO - replace with correct return value and proof
}

}
