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
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies low <= #[trigger] f(p[i]) <= high by {
            assert(p[i] == s[i]);
        }
        lemma_seq_fold_left_sum_le(p, init, low, high, f);
        assert(s.last() == s[(s.len() - 1) as int]);
        assert(s.len() == p.len() + 1);
        assert(s.len() * low == p.len() * low + low) by (nonlinear_arith) requires s.len() == p.len() + 1;
        assert(s.len() * high == p.len() * high + high) by (nonlinear_arith) requires s.len() == p.len() + 1;
    }
}

} // verus!
