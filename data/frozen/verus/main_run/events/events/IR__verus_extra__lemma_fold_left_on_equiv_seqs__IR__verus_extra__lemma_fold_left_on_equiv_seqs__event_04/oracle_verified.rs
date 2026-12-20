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
    decreases s1.len(),
{
    if s1.len() > 0 {
        lemma_fold_left_on_equiv_seqs(s1.drop_last(), s2.drop_last(), key, init, f);
    }
}

} // verus!
