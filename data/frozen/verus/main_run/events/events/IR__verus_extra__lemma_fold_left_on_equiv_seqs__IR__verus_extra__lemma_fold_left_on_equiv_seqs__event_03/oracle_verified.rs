use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_fold_left_on_equiv_seqs<A, B>(
    s1: Seq<A>, s2: Seq<A>, n: nat, eq: spec_fn(A, A) -> bool,
    init: B, f: spec_fn(B, A) -> B,
)
    requires
        n <= s1.len(), n <= s2.len(),
        (forall|i: int| 0 <= i < n ==> eq(s1[i], s2[i])),
        (forall|b: B, a1: A, a2: A| #[trigger] eq(a1, a2) ==> #[trigger] f(b, a1) == f(b, a2)),
    ensures
        s1.subrange(0, n as int).fold_left(init, f) == s2.subrange(0, n as int).fold_left(init, f),
    decreases n,
{
    if n > 0 {
        lemma_fold_left_on_equiv_seqs(s1, s2, (n - 1) as nat, eq, init, f);
        assert(s1.subrange(0, n as int).drop_last() =~= s1.subrange(0, (n - 1) as int));
        assert(s2.subrange(0, n as int).drop_last() =~= s2.subrange(0, (n - 1) as int));
    }
}

} // verus!
