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

pub open spec fn gated_image<A, B>(s: Set<A>, f: spec_fn(A) -> B, enabled: bool) -> Set<B> {
    if enabled { s.map(f) } else { Set::empty() }
}

pub proof fn map_set_finite_auto<A, B>()
    ensures
        forall|s: Set<A>, f: spec_fn(A) -> B| s.finite() ==> #[trigger] (s.map(f).finite()),
        forall|s: Set<A>, f: spec_fn(A) -> B, enabled: bool|
            s.finite() ==> #[trigger] (gated_image(s, f, enabled).finite()),
{
    assert forall|s: Set<A>, f: spec_fn(A) -> B| s.finite() implies #[trigger] (s.map(f).finite()) by {
        map_finite(s, f);
    }
    assert forall|s: Set<A>, f: spec_fn(A) -> B, enabled: bool|
        s.finite() implies #[trigger] (gated_image(s, f, enabled).finite()) by {
        if enabled {
            map_finite(s, f);
        }
    }
}

pub fn image_processing_enabled<A, B>(enabled: bool, Ghost(s): Ghost<Set<A>>, Ghost(f): Ghost<spec_fn(A) -> B>) -> (result: bool)
    requires s.finite(),
    ensures result == enabled, gated_image(s, f, result).finite(),
{
    proof { map_set_finite_auto::<A, B>(); }
    enabled
}

} // verus!
