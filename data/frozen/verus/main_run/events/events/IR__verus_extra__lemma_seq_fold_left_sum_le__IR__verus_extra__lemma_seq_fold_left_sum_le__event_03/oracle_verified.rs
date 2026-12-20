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
        let p = s.drop_last();
        if p.len() > 0 {
            assert forall|i: int| 0 <= i < p.len() - 1 implies f(p[i]) <= high by {
                assert(p[i] == s[i]);
            }
            assert(p[p.len() - 1] == s[p.len() - 1]);
        }
        lemma_seq_fold_left_sum_le(p, init, high, high, f);
        assert(s.last() == s[s.len() - 1]);
        assert(p.len() == s.len() - 1);
        if p.len() > 0 {
            assert((p.len() - 1) * high + high == p.len() * high) by (nonlinear_arith);
        } else {
            assert(s.len() == 1);
        }
        assert(p.fold_left(init, |acc: int, x: A| acc + f(x)) <= init + p.len() * high);
        assert(s.fold_left(init, |acc: int, x: A| acc + f(x)) == p.fold_left(init, |acc: int, x: A| acc + f(x)) + f(s.last()));
    }
}

} // verus!
