use vstd::prelude::*;

fn main() {}

verus!{

spec fn predicate_flags_match<A>(s: Seq<A>, pred: spec_fn(A) -> bool, flags: Seq<bool>) -> bool {
    flags.len() == s.len()
    && forall |i: int| 0 <= i < s.len() ==> #[trigger] flags[i] == pred(s[i])
}

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool, flags: Seq<bool>)
    requires
        predicate_flags_match(s, pred, flags),
        forall |i: int| 0 <= i < flags.len() ==> !#[trigger] flags[i],
    ensures s.filter(pred).len() == 0,
{
    reveal(Seq::filter);
    if s.filter(pred).len() > 0 {
        let e = s.filter(pred)[0];
        assert(s.filter(pred).contains(e));
        s.lemma_filter_contains_rev(pred, e);
        s.lemma_filter_pred(pred, 0);
        let i = choose |i: int| 0 <= i < s.len() && s[i] == e;
        assert(flags[i] == pred(s[i]));
        assert(!flags[i]);
        assert(!pred(e));
        assert(pred(e));
    }
}

}
