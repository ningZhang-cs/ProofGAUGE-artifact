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
    requires s.no_duplicates(),
    ensures
        s.filter(pred).no_duplicates(),
        (forall |i: int| 0 <= i < s.len() ==> pred(s[i])) ==> s.filter(pred) == s,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let t = s.drop_last();
        assert(t.no_duplicates());
        seq_filter_preserves_no_duplicates(t, pred);
        seq_filter_is_a_subset_of_original_seq(t, pred);
        assert(!t.contains(s.last()));
        assert(!t.filter(pred).contains(s.last()));
        assert(s =~= t.push(s.last()));
        if forall |i: int| 0 <= i < s.len() ==> pred(s[i]) {
            assert forall |i: int| 0 <= i < t.len() implies pred(t[i]) by { }
            assert(pred(s.last()));
            assert(t.filter(pred) =~= t);
            assert(s.filter(pred) =~= s);
        }
    }
}

}
