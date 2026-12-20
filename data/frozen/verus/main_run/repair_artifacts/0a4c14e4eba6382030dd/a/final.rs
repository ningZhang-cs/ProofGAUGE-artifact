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
    init: B, f: spec_fn(B, A) -> B, i: int)
    requires
        s1.len() == s2.len(),
        0 <= i <= s1.len(),
        forall|j: int| 0 <= j < s1.len() ==> key(s1[j]) == key(s2[j]),
        forall|b: B, a1: A, a2: A| key(a1) == #[trigger] key(a2) ==> #[trigger] f(b, a1) == f(b, a2),
    ensures
        s1.subrange(0, i).fold_left(init, f) == s2.subrange(0, i).fold_left(init, f),
    decreases i,
{
    let p1 = s1.subrange(0, i);
    let p2 = s2.subrange(0, i);
    reveal(Seq::fold_left);
    if i > 0 {
        lemma_fold_prefix(s1, s2, key, init, f, i - 1);
        assert(p1.drop_last() =~= s1.subrange(0, i - 1));
        assert(p2.drop_last() =~= s2.subrange(0, i - 1));
        assert(p1.last() == s1[i - 1]);
        assert(p2.last() == s2[i - 1]);
        assert(key(s1[i - 1]) == key(s2[i - 1]));
    }
}

} // verus!
