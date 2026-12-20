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

pub open spec fn selected_unique<A>(s: Seq<A>, pred: spec_fn(A) -> bool) -> bool {
    s.no_duplicates() && forall|i: int| 0 <= i < s.len() ==> pred(#[trigger] s[i])
}

proof fn filter_no_duplicates_helper<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires s.no_duplicates(),
    ensures selected_unique(s.filter(pred), pred),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let prefix = s.drop_last();
        assert(prefix.no_duplicates());
        filter_no_duplicates_helper(prefix, pred);
        seq_filter_is_a_subset_of_original_seq(prefix, pred);
        assert(!prefix.contains(s.last()));
        assert(!prefix.filter(pred).contains(s.last()));
        if pred(s.last()) {
            assert(prefix.filter(pred).push(s.last()).no_duplicates());
        }
    }
}

pub proof fn seq_filter_preserves_no_duplicates<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires s.no_duplicates(),
    ensures selected_unique(s.filter(pred), pred)
{
    filter_no_duplicates_helper(s, pred);
}

}
