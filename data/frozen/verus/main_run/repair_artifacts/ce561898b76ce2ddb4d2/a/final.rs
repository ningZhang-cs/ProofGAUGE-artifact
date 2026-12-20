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
    assert forall|n: int| 0 <= n <= s.len() implies
        init + mapped_sum(s.subrange(0, n), f) <= init + n * high by {
        let prefix = s.subrange(0, n);
        assert forall|i: int| 0 <= i < prefix.len() implies f(prefix[i]) <= high by {
            assert(prefix[i] == s[i]);
        }
        lemma_mapped_sum_bound(prefix, high, f);
    }
}

proof fn lemma_mapped_sum_bound<A>(s: Seq<A>, high: int, f: spec_fn(A) -> int)
    requires forall|i: int| 0 <= i < s.len() ==> f(s[i]) <= high,
    ensures mapped_sum(s, f) <= s.len() * high,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies f(t[i]) <= high by {
            assert(t[i] == s[i]);
        }
        lemma_mapped_sum_bound(t, high, f);
        assert(s.last() == s[(s.len() - 1) as int]);
        assert(s.len() as int * high == t.len() as int * high + high) by (nonlinear_arith)
            requires s.len() as int == t.len() as int + 1;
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
