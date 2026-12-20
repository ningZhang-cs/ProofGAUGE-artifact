use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn seq_filter_is_a_subset_of_original_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        forall |e: A| s.filter(pred).contains(e) ==> #[trigger] s.contains(e),
        forall |i: int| 0 <= i < s.filter(pred).len() ==> s.contains(#[trigger] s.filter(pred)[i]), // 2nd form

{unimplemented!()}

/* Seq::filter is an opaque spec function. It needs to be revealed in proof code */

pub proof fn seq_filter_preserves_no_duplicates<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall|i: int, j: int| 0 <= i < j < s.len() && pred(s[i]) && pred(s[j]) ==> s[i] != s[j],
    ensures s.filter(pred).no_duplicates()
    decreases s.len()
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < t.len() && pred(t[i]) && pred(t[j]) implies t[i] != t[j] by {
            assert(t[i] == s[i] && t[j] == s[j]);
        }
        seq_filter_preserves_no_duplicates(t, pred);
        if pred(s.last()) {
            assert(!t.filter(pred).contains(s.last())) by {
                if t.filter(pred).contains(s.last()) {
                    seq_filter_is_a_subset_of_original_seq(t, pred);
                    assert(t.contains(s.last()));
                    let i = choose|i: int| 0 <= i < t.len() && t[i] == s.last();
                    assert(s[i] == t[i]);
                    assert(s[s.len() - 1] == s.last());
                }
            }
        }
    }
}

}
