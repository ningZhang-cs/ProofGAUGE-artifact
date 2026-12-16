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
}

} // verus!
