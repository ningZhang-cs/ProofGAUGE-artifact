use vstd::prelude::*;

fn main() {}

verus!{

/* Seq::filter is an opaque spec function in vstd. It needs to be revealed in the proof code */

proof fn all_rejected_filter_empty<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |i: int| 0 <= i < s.len() ==> !pred(#[trigger] s[i]),
    ensures s.filter(pred).len() == 0,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        assert forall |i: int| 0 <= i < rest.len() implies !pred(#[trigger] rest[i]) by {
            assert(rest[i] == s[i]);
        }
        all_rejected_filter_empty(rest, pred);
        assert(!pred(s.last()));
    }
}

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool, exempt: Option<int>)
    requires forall |i: int| 0 <= i < s.len() && Some(i) != exempt ==> !pred(#[trigger] s[i]),
    ensures s.filter(pred).len() <= 1,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        assert forall |i: int| 0 <= i < rest.len() && Some(i) != exempt implies !pred(#[trigger] rest[i]) by {
            assert(rest[i] == s[i]);
        }
        seq_pred_false_on_all_elements_implies_empty_filter(rest, pred, exempt);
        if pred(s.last()) {
            assert(Some((s.len() - 1) as int) == exempt);
            assert forall |i: int| 0 <= i < rest.len() implies !pred(#[trigger] rest[i]) by {
                assert(Some(i) != exempt);
                assert(rest[i] == s[i]);
            }
            all_rejected_filter_empty(rest, pred);
        }
    }
}

}
