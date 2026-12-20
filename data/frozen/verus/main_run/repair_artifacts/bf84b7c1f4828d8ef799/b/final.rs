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

proof fn element_outside_set(s: Seq<nat>) -> (r: nat)
    ensures !s.contains(r),
{
    let m = max_of_set(s.to_set());
    let r = (m + 1) as nat;
    if s.contains(r) {
        assert(s.to_set().contains(r));
    }
    r
}
}
