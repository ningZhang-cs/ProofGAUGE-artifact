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
    decreases s1.len(),
{
    if s1.len() > 0 {
        lemma_fold_left_on_equiv_seqs(s1.drop_last(), s2.drop_last(), eq, init1, init2, rel, f);
    }
}

} // verus!
