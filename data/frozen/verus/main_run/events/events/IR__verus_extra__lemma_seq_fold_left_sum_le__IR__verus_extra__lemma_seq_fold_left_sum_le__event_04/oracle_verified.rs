use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn mapped_sum<A>(s: Seq<A>, f: spec_fn(A) -> int) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { mapped_sum(s.drop_last(), f) + f(s.last()) }
}

pub proof fn lemma_seq_fold_left_sum_le<A>(s: Seq<A>, init: int, high: int, f: spec_fn(A) -> int)
    requires
        forall|i: int| 0 <= i < s.len() ==> f(s[i]) <= high,
    ensures
        forall|n: int| 0 <= n <= s.len() ==>
            init + mapped_sum(s.subrange(0, n), f) <= init + n * high,
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies f(p[i]) <= high by {
            assert(p[i] == s[i]);
        }
        lemma_seq_fold_left_sum_le(p, init, high, f);
        assert forall|n: int| 0 <= n <= s.len() implies
            init + mapped_sum(s.subrange(0, n), f) <= init + n * high by {
            if n < s.len() {
                assert(p.subrange(0, n) =~= s.subrange(0, n));
            } else {
                let q = s.subrange(0, n);
                assert(q =~= s);
                assert(p.subrange(0, p.len() as int) =~= p);
                assert(s.last() == s[s.len() - 1]);
                assert(s.len() == p.len() + 1);
                assert(s.len() * high == p.len() * high + high) by (nonlinear_arith)
                    requires s.len() == p.len() + 1;
            }
        }
    } else {
        assert(s.subrange(0, 0) =~= s);
    }
}

} // verus!
