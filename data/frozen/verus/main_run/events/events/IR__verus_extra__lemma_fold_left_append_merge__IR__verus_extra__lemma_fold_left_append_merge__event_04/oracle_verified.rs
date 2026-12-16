use vstd::prelude::*;
fn main() {}
verus! {
// Flatten by consuming the input from the front.
pub open spec fn flatten<A, B>(s: Seq<A>, f: spec_fn(A) -> Seq<B>) -> Seq<B> {
    s.fold_left_alt(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a))
}
pub proof fn lemma_fold_left_append_merge<A, B>(s1: Seq<A>, s2: Seq<A>, f: spec_fn(A) -> Seq<B>)
    ensures flatten(s1 + s2, f) == flatten(s1, f) + flatten(s2, f),
{
    lemma_standard(s1, s2, f, Seq::empty());
    (s1 + s2).lemma_fold_left_alt(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a));
    s1.lemma_fold_left_alt(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a));
    s2.lemma_fold_left_alt(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a));
}
proof fn lemma_standard<A, B>(s1: Seq<A>, s2: Seq<A>, f: spec_fn(A) -> Seq<B>, init: Seq<B>)
    ensures
        (s1 + s2).fold_left(init, |acc: Seq<B>, a: A| acc + f(a)) == s1.fold_left(init, |acc: Seq<B>, a: A| acc + f(a)) + s2.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s2 == Seq::<A>::empty());
    } else {
        lemma_standard(s1, s2.drop_last(), f, init);
        assert((s1 + s2).drop_last() == s1 + s2.drop_last());
        assert((s1 + s2).last() == s2.last());
        assert((s1.fold_left(init, |acc: Seq<B>, a: A| acc + f(a)) + s2.drop_last().fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a))) + f(s2.last()) == s1.fold_left(init, |acc: Seq<B>, a: A| acc + f(a)) + (s2.drop_last().fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)) + f(s2.last())));
    }
}

}
