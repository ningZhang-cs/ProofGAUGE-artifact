use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_fold_left_on_equiv_seqs<A, B>(
    s1: Seq<A>, s2: Seq<A>, eq: spec_fn(A, A) -> bool,
    init1: B, init2: B, rel: spec_fn(B, B) -> bool, f: spec_fn(B, A) -> B,
)
    requires
        s1.len() == s2.len(),
        (forall|i: int| 0 <= i < s1.len() ==> eq(s1[i], s2[i])),
        rel(init1, init2),
        (forall|b1: B, b2: B, a1: A, a2: A|
            #[trigger] rel(b1, b2) && #[trigger] eq(a1, a2) ==> rel(f(b1, a1), f(b2, a2))),
    ensures
        rel(s1.fold_left(init1, f), s2.fold_left(init2, f)),
{
    assert(s1.subrange(0, s1.len() as int) =~= s1);
    assert(s2.subrange(0, s1.len() as int) =~= s2);
    lemma_fold_prefix(s1, s2, eq, init1, init2, rel, f, s1.len() as int);
}

proof fn lemma_fold_prefix<A, B>(s1: Seq<A>, s2: Seq<A>, eq: spec_fn(A, A) -> bool,
    init1: B, init2: B, rel: spec_fn(B, B) -> bool, f: spec_fn(B, A) -> B, i: int)
    requires
        s1.len() == s2.len(),
        0 <= i <= s1.len(),
        forall|j: int| 0 <= j < s1.len() ==> eq(s1[j], s2[j]),
        rel(init1, init2),
        forall|b1: B, b2: B, a1: A, a2: A|
            #[trigger] rel(b1, b2) && #[trigger] eq(a1, a2) ==> rel(f(b1, a1), f(b2, a2)),
    ensures
        rel(s1.subrange(0, i).fold_left(init1, f), s2.subrange(0, i).fold_left(init2, f)),
    decreases i,
{
    let p1 = s1.subrange(0, i);
    let p2 = s2.subrange(0, i);
    reveal(Seq::fold_left);
    if i > 0 {
        lemma_fold_prefix(s1, s2, eq, init1, init2, rel, f, i - 1);
        assert(p1.drop_last() =~= s1.subrange(0, i - 1));
        assert(p2.drop_last() =~= s2.subrange(0, i - 1));
        assert(p1.last() == s1[i - 1]);
        assert(p2.last() == s2[i - 1]);
        assert(eq(s1[i - 1], s2[i - 1]));
        let b1 = s1.subrange(0, i - 1).fold_left(init1, f);
        let b2 = s2.subrange(0, i - 1).fold_left(init2, f);
        assert(rel(b1, b2));
        assert(rel(f(b1, s1[i - 1]), f(b2, s2[i - 1])));
    }
}

} // verus!
