use vstd::prelude::*;
fn main() {}
verus! {

#[verifier::external_body]
pub proof fn map_finite<A, B>(s: Set<A>, f: spec_fn(A) -> B)
    requires
        s.finite(),
    ensures
        s.map(f).finite(),
{
    unimplemented!()
}

pub proof fn map_set_finite_auto<A, B>()
    ensures
        forall|s: Set<A>, f: spec_fn(A) -> B| s.finite() ==> #[trigger] (s.map(f).finite()),
        forall|s: Set<A>, f: spec_fn(A) -> B, g: spec_fn(A) -> B|
            s.finite() ==> #[trigger] (s.map(f).union(s.map(g)).finite()),
{
    assert forall|s: Set<A>, f: spec_fn(A) -> B| s.finite() implies #[trigger] (s.map(f).finite()) by {
        map_finite(s, f);
    }
    assert forall|s: Set<A>, f: spec_fn(A) -> B, g: spec_fn(A) -> B|
        s.finite() implies #[trigger] (s.map(f).union(s.map(g)).finite()) by {
        map_finite(s, f);
        map_finite(s, g);
    }
}

} // verus!
