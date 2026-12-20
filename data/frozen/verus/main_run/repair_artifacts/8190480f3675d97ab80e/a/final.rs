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

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
        (r == 0) <==> (s == Set::<nat>::empty()),
{
    if s == Set::<nat>::empty() {
        0
    } else {
        let max = max_of_set(s);
        let r = max + 1;
        assert(!s.contains(r));
        r
    }
}
}
