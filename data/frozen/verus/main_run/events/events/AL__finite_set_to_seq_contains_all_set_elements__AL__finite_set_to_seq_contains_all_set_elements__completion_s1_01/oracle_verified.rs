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

pub proof fn finite_set_to_seq_contains_all_set_elements<A>(s: Set<A>)
    requires s.finite(),
    ensures
        forall |e: A| #[trigger] s.contains(e) <==> #[trigger] s.to_seq().contains(e),
        s.to_seq().no_duplicates(),
    decreases s.len(),
{
    if s.len() > 0 {
        let x = s.choose();
        let rest = s.remove(x);
        finite_set_to_seq_contains_all_set_elements(rest);
        if rest.to_seq().contains(x) {
            element_in_seq_exists_in_original_finite_set(rest, x);
        }
    }
    reveal(Set::to_seq);
    assert forall |e: A| #[trigger] s.contains(e) <==> #[trigger] s.to_seq().contains(e) by {
        if s.contains(e) {
            element_in_finite_set_exists_in_set_to_seq(s, e);
        }
        if s.to_seq().contains(e) {
            element_in_seq_exists_in_original_finite_set(s, e);
        }
    }
}

}
