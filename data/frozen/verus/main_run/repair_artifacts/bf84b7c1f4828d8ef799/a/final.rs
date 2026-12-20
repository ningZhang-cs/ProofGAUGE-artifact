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
    let occupied = s.to_set();
    let max = max_of_set(occupied);
    let r = max + 1;
    reveal(Seq::<_>::to_set);
    reveal(Seq::<_>::contains);
    assert(occupied.contains(r) == s.contains(r));
    assert(!occupied.contains(r));
    assert(!s.contains(r));
    r
}
}
