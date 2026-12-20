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

pub open spec fn seq_has_element_at_index<A>(seq: Seq<A>, e: A) -> bool {
    exists |i: int| 0 <= i < seq.len() && #[trigger] seq[i] == e
}

pub proof fn finite_set_to_seq_contains_all_set_elements<A>(s: Set<A>)
    requires s.finite(),
    ensures forall |e: A| #[trigger] s.contains(e) <==> #[trigger] seq_has_element_at_index(s.to_seq(), e),
{
    assert forall |e: A| #[trigger] s.contains(e) <==> #[trigger] s.to_seq().contains(e) by {
        if s.contains(e) {
            element_in_finite_set_exists_in_set_to_seq(s, e);
        }
        if s.to_seq().contains(e) {
            element_in_seq_exists_in_original_finite_set(s, e);
        }
    }
    assert forall |e: A| #[trigger] s.contains(e) <==> #[trigger] seq_has_element_at_index(s.to_seq(), e) by {
        assert(s.to_seq().contains(e) <==> seq_has_element_at_index(s.to_seq(), e));
    }
}

}
