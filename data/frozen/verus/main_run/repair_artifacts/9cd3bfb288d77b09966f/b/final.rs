use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_seq_fold_left_sum_le<A>(s: Seq<A>, init: int, low: int, high: int, f: spec_fn(A) -> int)
    requires
        forall|i: int| 0 <= i < s.len() ==> low <= #[trigger] f(s[i]) <= high,
    ensures
        init + s.len() * low <= s.fold_left(init, |acc: int, x: A| acc + f(x)),
        s.fold_left(init, |acc: int, x: A| acc + f(x)) <= init + s.len() * high,
    decreases s.len(),
{
    lemma_fold_sum_lower_bound(s, init, low, f);
    lemma_fold_sum_bound(s, init, high, f);
}

proof fn lemma_fold_sum_lower_bound<A>(s: Seq<A>, init: int, low: int, f: spec_fn(A) -> int)
    requires forall|i: int| 0 <= i < s.len() ==> low <= f(s[i]),
    ensures init + s.len() * low <= s.fold_left(init, |acc: int, x: A| acc + f(x)),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies low <= f(t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_fold_sum_lower_bound(t, init, low, f);
        assert(s.last() == s[s.len() - 1]);
        assert(s.len() as int * low == (s.len() as int - 1) * low + low) by (nonlinear_arith);
    }
}

proof fn lemma_fold_sum_bound<A>(s: Seq<A>, init: int, high: int, f: spec_fn(A) -> int)
    requires forall|i: int| 0 <= i < s.len() ==> f(s[i]) <= high,
    ensures s.fold_left(init, |acc: int, x: A| acc + f(x)) <= init + s.len() * high,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies f(t[i]) <= high by {
            assert(t[i] == s[i]);
        }
        lemma_fold_sum_bound(t, init, high, f);
        assert(s.last() == s[s.len() - 1]);
        assert(s.len() as int * high == (s.len() as int - 1) * high + high) by (nonlinear_arith);
    }
}

} // verus!
