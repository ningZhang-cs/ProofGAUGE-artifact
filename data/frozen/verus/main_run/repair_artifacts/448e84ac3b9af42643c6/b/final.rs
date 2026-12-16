use vstd::prelude::*;
fn main() {}
verus! {

proof fn lemma_fold_with_prefix<A, B>(s: Seq<A>, prefix: Seq<B>, f: spec_fn(A) -> Seq<B>)
    ensures
        s.fold_left(prefix, |acc: Seq<B>, a: A| acc + f(a))
            == prefix + s.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(prefix + Seq::<B>::empty() =~= prefix);
    } else {
        lemma_fold_with_prefix(s.drop_last(), prefix, f);
        let folded = s.drop_last().fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a));
        assert((prefix + folded) + f(s.last()) =~= prefix + (folded + f(s.last())));
    }
}

pub proof fn lemma_fold_left_append_merge<A, B>(s1: Seq<A>, s2: Seq<A>, f: spec_fn(A) -> Seq<B>, init: Seq<B>)
    ensures
        (s1 + s2).fold_left(init, |acc: Seq<B>, a: A| acc + f(a)) == s1.fold_left(
            init,
            |acc: Seq<B>, a: A| acc + f(a),
        ) + s2.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)),
    decreases s2.len(),
{
    let op = |acc: Seq<B>, a: A| acc + f(a);
    let s = s1 + s2;
    assert(s.subrange(0, s1.len() as int) =~= s1);
    assert(s.subrange(s1.len() as int, s.len() as int) =~= s2);
    s.lemma_fold_left_split(init, op, s1.len() as int);
    lemma_fold_with_prefix(s2, s1.fold_left(init, op), f);
}

} // verus!
