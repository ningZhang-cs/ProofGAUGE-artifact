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

pub open spec fn image_by_membership<A, B>(s: Set<A>, f: spec_fn(A) -> B) -> Set<B> {
    Set::new(|b: B| exists|a: A| s.contains(a) && f(a) == b)
}

pub proof fn map_set_finite_auto<A, B>()
    ensures
        forall|s: Set<A>, f: spec_fn(A) -> B| s.finite() ==> #[trigger] (image_by_membership(s, f).finite()),
        forall|s: Set<A>, f: spec_fn(A) -> B| #[trigger] image_by_membership(s, f) =~= s.map(f),
{
    assert forall|s: Set<A>, f: spec_fn(A) -> B| #[trigger] image_by_membership(s, f) =~= s.map(f) by {
        assert(image_by_membership(s, f) =~= s.map(f));
    }
    assert forall|s: Set<A>, f: spec_fn(A) -> B| s.finite() implies #[trigger] (image_by_membership(s, f).finite()) by {
        map_finite(s, f);
        assert(image_by_membership(s, f) =~= s.map(f));
    }
}

} // verus!
