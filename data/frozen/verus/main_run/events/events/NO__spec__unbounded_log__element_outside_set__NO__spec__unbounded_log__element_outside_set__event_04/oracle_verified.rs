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
    vstd::seq_lib::seq_to_set_is_finite(s);
    let m = max_of_set(s.to_set());
    assert forall|x: nat| s.contains(x) implies x <= m by {
        assert(s.to_set().contains(x));
    }
    m + 1
}
}
