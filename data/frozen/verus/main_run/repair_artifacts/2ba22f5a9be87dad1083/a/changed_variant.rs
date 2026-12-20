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
}

}
