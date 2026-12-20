use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_fold_left_on_equiv_seqs<A, B, K>(
    s1: Seq<A>, s2: Seq<A>, key: spec_fn(A) -> K,
    init: B, f: spec_fn(B, A) -> B,
)
    requires
        s1.len() == s2.len(),
        (forall|i: int| 0 <= i < s1.len() ==> key(s1[i]) == key(s2[i])),
        (forall|b: B, a1: A, a2: A| key(a1) == #[trigger] key(a2) ==> #[trigger] f(b, a1) == f(b, a2)),
    ensures
        s1.fold_left(init, f) == s2.fold_left(init, f),
{
    lemma_fold_prefix(s1, s2, key, init, f, s1.len() as int);
    assert(s1.subrange(0, s1.len() as int) =~= s1);
    assert(s2.subrange(0, s1.len() as int) =~= s2);
}

proof fn lemma_fold_prefix<A, B, K>(s1: Seq<A>, s2: Seq<A>, key: spec_fn(A) -> K,
    init: B, f: spec_fn(B, A) -> B, n: int)
    requires
        s1.len() == s2.len(),
        0 <= n <= s1.len(),
        forall|i: int| 0 <= i < s1.len() ==> key(s1[i]) == key(s2[i]),
        forall|b: B, a1: A, a2: A| key(a1) == #[trigger] key(a2) ==> #[trigger] f(b, a1) == f(b, a2),
    ensures s1.subrange(0, n).fold_left(init, f) == s2.subrange(0, n).fold_left(init, f),
    decreases n,
{
    if n > 0 {
        lemma_fold_prefix(s1, s2, key, init, f, n - 1);
        let p1 = s1.subrange(0, n);
        let p2 = s2.subrange(0, n);
        assert(p1.drop_last() =~= s1.subrange(0, n - 1));
        assert(p2.drop_last() =~= s2.subrange(0, n - 1));
        assert(p1.last() == s1[n - 1]);
        assert(p2.last() == s2[n - 1]);
        assert(key(s1[n - 1]) == key(s2[n - 1]));
    }
}
} // verus!
