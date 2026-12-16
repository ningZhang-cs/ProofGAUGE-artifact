use vstd::prelude::*;
fn main() {}
verus! {
// Missing chunks contribute no output.
pub open spec fn chunk_or_empty<B>(chunk: Option<Seq<B>>) -> Seq<B> {
    match chunk { Some(s) => s, None => Seq::empty() }
}
pub proof fn lemma_fold_left_append_merge<A, B>(s1: Seq<A>, s2: Seq<A>, f: spec_fn(A) -> Option<Seq<B>>)
    ensures
        (s1 + s2).fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a))) == s1.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a))) + s2.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a))),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s2 == Seq::<A>::empty());
    } else {
        lemma_fold_left_append_merge(s1, s2.drop_last(), f);
        assert((s1 + s2).drop_last() == s1 + s2.drop_last());
        assert((s1 + s2).last() == s2.last());
        assert((s1.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a))) + s2.drop_last().fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a)))) + chunk_or_empty(f(s2.last())) == s1.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a))) + (s2.drop_last().fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a))) + chunk_or_empty(f(s2.last()))));
    }
}
}
