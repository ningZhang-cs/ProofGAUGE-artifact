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

pub fn finite_set_to_seq_contains_all_set_elements(
    s: Ghost<Set<u64>>, values: &Vec<u64>, needle: u64,
) -> (found: bool)
    requires s@.finite(), values@ == s@.to_seq(),
    ensures found <==> s@.contains(needle),
{
    proof {
        if s@.contains(needle) { element_in_finite_set_exists_in_set_to_seq(s@, needle); }
        if s@.to_seq().contains(needle) { element_in_seq_exists_in_original_finite_set(s@, needle); }
    }
    let mut i: usize = 0;
    while i < values.len()
        invariant
            s@.finite(),
            values@ == s@.to_seq(),
            i <= values.len(),
            forall |j: int| 0 <= j < i ==> values@[j] != needle,
        decreases values.len() - i,
    {
        if values[i] == needle {
            assert(values@.contains(needle));
            proof { element_in_seq_exists_in_original_finite_set(s@, needle); }
            return true;
        }
        i = i + 1;
    }
    assert(!values@.contains(needle));
    false
}

}
