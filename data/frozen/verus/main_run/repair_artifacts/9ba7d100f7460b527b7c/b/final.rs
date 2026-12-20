use vstd::prelude::*;

fn main() {}

verus!{

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |e: A| #![auto] s.contains(e) ==> !pred(e),
    ensures
        s.filter(pred).len() == 0,
        forall |i: int| 0 <= i <= s.len() ==> #[trigger] s.take(i).filter(pred).len() == 0,
{
    reveal(Seq::filter);
    if s.filter(pred).len() > 0 {
        let e = s.filter(pred)[0];
        assert(s.filter(pred).contains(e));
        s.lemma_filter_contains_rev(pred, e);
        s.lemma_filter_pred(pred, 0);
        assert(!pred(e));
        assert(pred(e));
    }
    assert forall |i: int| 0 <= i <= s.len() implies s.take(i).filter(pred).len() == 0 by {
        let prefix = s.take(i);
        if prefix.filter(pred).len() > 0 {
            let e = prefix.filter(pred)[0];
            assert(prefix.filter(pred).contains(e));
            prefix.lemma_filter_contains_rev(pred, e);
            prefix.lemma_filter_pred(pred, 0);
            assert(prefix.contains(e));
            let j = choose |j: int| 0 <= j < prefix.len() && prefix[j] == e;
            assert(s[j] == e);
            assert(s.contains(e));
            assert(!pred(e));
            assert(pred(e));
        }
    }
}

}
