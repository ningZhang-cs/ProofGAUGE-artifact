use vstd::prelude::*;

fn main() {}

verus!{

proof fn rejected_empty<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |e: A| #![auto] s.contains(e) ==> !pred(e),
    ensures s.filter(pred).len() == 0,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert forall |e: A| s.drop_last().contains(e) implies !pred(e) by {
            assert(s.contains(e));
        }
        rejected_empty(s.drop_last(), pred);
        assert(s.contains(s.last()));
    }
}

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
    reveal(predicate_flags_match);
    assert forall |e: A| s.contains(e) implies !pred(e) by {
        let i = choose |i: int| 0 <= i < s.len() && s[i] == e;
        assert(flags[i] == pred(s[i]));
        assert(!flags[i]);
    }
    rejected_empty(s, pred);
}

}
