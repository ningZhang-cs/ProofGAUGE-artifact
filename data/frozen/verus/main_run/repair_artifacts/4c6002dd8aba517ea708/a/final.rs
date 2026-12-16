use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_seq_fold_left_sum_le<A>(s: Seq<A>, init: int, high: int, last_high: int, f: spec_fn(A) -> int)
    requires
        forall|i: int| 0 <= i < s.len() - 1 ==> f(s[i]) <= high,
        s.len() > 0 ==> f(s[s.len() - 1]) <= last_high,
    ensures
        s.fold_left(init, |acc: int, x: A| acc + f(x)) <=
            if s.len() == 0 { init } else { init + (s.len() - 1) * high + last_high },
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies f(t[i]) <= high by {
            assert(t[i] == s[i]);
        }
        lemma_sum_bound(t, init, high, f);
        assert(s.last() == s[(s.len() - 1) as int]);
    }
}

proof fn lemma_sum_bound<A>(s: Seq<A>, init: int, high: int, f: spec_fn(A) -> int)
    requires forall|i: int| 0 <= i < s.len() ==> f(s[i]) <= high,
    ensures s.fold_left(init, |acc: int, x: A| acc + f(x)) <= init + s.len() * high,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies f(t[i]) <= high by {
            assert(t[i] == s[i]);
        }
        lemma_sum_bound(t, init, high, f);
        assert(s.last() == s[(s.len() - 1) as int]);
        assert(s.len() as int * high == t.len() as int * high + high) by (nonlinear_arith)
            requires s.len() as int == t.len() as int + 1;
    }
}

} // verus!
