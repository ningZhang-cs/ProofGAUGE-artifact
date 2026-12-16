use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
proof fn max_of_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
    decreases s.len(),
{
		unimplemented!()
}

fn element_outside_set(bound: u64, Ghost(s): Ghost<Set<nat>>) -> (r: u64)
    requires
        s.finite(),
        bound <= u64::MAX - 2,
        forall|x: nat| #[trigger] s.contains(x) ==> x <= bound as nat,
    ensures
        r == bound + 2,
        !s.contains(r as nat),
{
    bound + 2
}
}
