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

pub open spec fn constant_image<A, B>(s: Set<A>, b: B) -> Set<B> {
    s.map(|_a: A| b)
}

pub proof fn map_set_finite_auto<A, B>()
    ensures
        forall|s: Set<A>, f: spec_fn(A) -> B| s.finite() ==> #[trigger] (s.map(f).finite()),
        forall|s: Set<A>, b: B| #[trigger] (constant_image(s, b).finite()),
{
    assert forall|s: Set<A>, f: spec_fn(A) -> B| s.finite() implies #[trigger] s.map(f).finite() by {
        map_finite(s, f);
    }
    assert forall|s: Set<A>, b: B| #[trigger] constant_image(s, b).finite() by {
        if s.is_empty() {
            assert(constant_image(s, b) =~= Set::<B>::empty());
        } else {
            assert(constant_image(s, b) =~= Set::<B>::empty().insert(b));
        }
    }
}

} // verus!
