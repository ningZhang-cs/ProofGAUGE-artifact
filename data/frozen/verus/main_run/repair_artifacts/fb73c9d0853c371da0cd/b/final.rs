use vstd::prelude::*;

fn main() {}

verus! {

#[verifier::external_body]
proof fn element_in_finite_set_exists_in_set_to_seq<A>(s: Set<A>, e: A)
    requires s.finite(), s.contains(e),
    ensures s.to_seq().contains(e),
{ unimplemented!() }

#[verifier::external_body]
proof fn element_in_seq_exists_in_original_finite_set<A>(s: Set<A>, e: A)
    requires s.finite(), s.to_seq().contains(e),
    ensures s.contains(e),
{ unimplemented!() }

// Finite sets are enumerated normally; infinite sets have no finite enumeration.
pub open spec fn finite_set_to_seq_or_empty<A>(s: Set<A>) -> Seq<A> {
    if s.finite() { s.to_seq() } else { Seq::empty() }
}

pub proof fn finite_set_to_seq_contains_all_set_elements<A>(s: Set<A>)
    ensures forall |e: A| #[trigger] finite_set_to_seq_or_empty(s).contains(e)
        <==> (s.finite() && s.contains(e)),
        !s.finite() ==> finite_set_to_seq_or_empty(s) == Seq::<A>::empty(),
{
    if s.finite() {
        assert forall |e: A| #[trigger] finite_set_to_seq_or_empty(s).contains(e)
            <==> (s.finite() && s.contains(e)) by {
            if s.contains(e) {
                element_in_finite_set_exists_in_set_to_seq(s, e);
            }
            if s.to_seq().contains(e) {
                element_in_seq_exists_in_original_finite_set(s, e);
            }
        }
    } else {
        assert forall |e: A| #[trigger] finite_set_to_seq_or_empty(s).contains(e)
            <==> (s.finite() && s.contains(e)) by {
        }
    }

}

}
