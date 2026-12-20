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
}

} // verus!
