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

proof fn filter_unique_induction<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall|i: int, j: int| 0 <= i < j < s.len() && pred(s[i]) && pred(s[j]) ==> s[i] != s[j],
    ensures s.filter(pred).no_duplicates(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let prefix = s.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < prefix.len() && pred(prefix[i]) && pred(prefix[j]) implies prefix[i] != prefix[j] by {
            assert(prefix[i] == s[i] && prefix[j] == s[j]);
        }
        filter_unique_induction(prefix, pred);
        seq_filter_is_a_subset_of_original_seq(prefix, pred);
        if pred(s.last()) {
            assert(!prefix.contains(s.last())) by {
                if prefix.contains(s.last()) {
                    let i = choose|i: int| 0 <= i < prefix.len() && prefix[i] == s.last();
                    assert(prefix[i] == s[i]);
                    assert(s.last() == s[s.len() - 1]);
                    assert(pred(s[i]));
                    assert(s[i] != s[s.len() - 1]);
                }
            }
            assert(!prefix.filter(pred).contains(s.last()));
            assert(prefix.filter(pred).push(s.last()).no_duplicates());
        }
    }
}

pub proof fn seq_filter_preserves_no_duplicates<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall|i: int, j: int| 0 <= i < j < s.len() && pred(s[i]) && pred(s[j]) ==> s[i] != s[j],
    ensures s.filter(pred).no_duplicates()
{
    filter_unique_induction(s, pred);
}

}
