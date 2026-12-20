use vstd::prelude::*;

fn main() {}

verus!{

/* Seq::filter is an opaque spec function in vstd. It needs to be revealed in the proof code */

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |e: A| #![auto] s.contains(e) ==> !pred(e),
    ensures
        s.filter(pred).len() == 0,
        forall |i: int| 0 <= i <= s.len() ==> #[trigger] s.take(i).filter(pred).len() == 0,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        assert forall |e: A| rest.contains(e) implies !pred(e) by {
            let i = choose |i: int| 0 <= i < rest.len() && rest[i] == e;
            assert(s[i] == e);
            assert(s.contains(e));
        }
        seq_pred_false_on_all_elements_implies_empty_filter(rest, pred);
        assert(s.contains(s.last()));
        assert(!pred(s.last()));
    }
    assert forall |i: int| 0 <= i <= s.len() implies s.take(i).filter(pred).len() == 0 by {
        if i == s.len() {
            assert(s.take(i) =~= s);
        } else {
            let prefix = s.take(i);
            assert forall |e: A| prefix.contains(e) implies !pred(e) by {
                let j = choose |j: int| 0 <= j < prefix.len() && prefix[j] == e;
                assert(s[j] == e);
                assert(s.contains(e));
            }
            seq_pred_false_on_all_elements_implies_empty_filter(prefix, pred);
        }
    }
}

}
