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
        let rest_flags = flags.drop_last();
        assert forall |i: int| 0 <= i < rest.len() implies #[trigger] rest_flags[i] == pred(rest[i]) by {
            assert(rest_flags[i] == flags[i]);
            assert(rest[i] == s[i]);
        }
        assert forall |i: int| 0 <= i < rest_flags.len() implies !#[trigger] rest_flags[i] by {
            assert(rest_flags[i] == flags[i]);
        }
        seq_pred_false_on_all_elements_implies_empty_filter(rest, pred, rest_flags);
        assert(s.last() == s[(s.len() - 1) as int]);
        assert(!flags[(s.len() - 1) as int]);
        assert(!pred(s.last()));
    }
}

}
