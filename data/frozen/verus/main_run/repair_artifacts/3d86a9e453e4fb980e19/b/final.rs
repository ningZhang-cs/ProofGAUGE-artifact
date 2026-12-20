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

// Flatten by consuming the input from the front.
pub open spec fn flatten<A, B>(s: Seq<A>, f: spec_fn(A) -> Seq<B>) -> Seq<B> {
    s.fold_left_alt(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a))
}

proof fn lemma_alt_prefix<A, B>(s: Seq<A>, prefix: Seq<B>, f: spec_fn(A) -> Seq<B>)
    ensures s.fold_left_alt(prefix, |acc: Seq<B>, a: A| acc + f(a))
        == prefix + flatten(s, f),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(prefix + Seq::<B>::empty() =~= prefix);
    } else {
        lemma_alt_prefix(s.drop_first(), prefix + f(s.first()), f);
        lemma_alt_prefix(s.drop_first(), f(s.first()), f);
        assert((prefix + f(s.first())) + flatten(s.drop_first(), f)
            =~= prefix + (f(s.first()) + flatten(s.drop_first(), f)));
    }
}

proof fn lemma_alt_split<A, B>(s1: Seq<A>, s2: Seq<A>, prefix: Seq<B>, f: spec_fn(A) -> Seq<B>)
    ensures (s1 + s2).fold_left_alt(prefix, |acc: Seq<B>, a: A| acc + f(a))
        == s2.fold_left_alt(s1.fold_left_alt(prefix, |acc: Seq<B>, a: A| acc + f(a)),
            |acc: Seq<B>, a: A| acc + f(a)),
    decreases s1.len(),
{
    if s1.len() == 0 {
        assert(s1 + s2 =~= s2);
    } else {
        assert((s1 + s2).drop_first() =~= s1.drop_first() + s2);
        lemma_alt_split(s1.drop_first(), s2, prefix + f(s1.first()), f);
    }
}

pub proof fn lemma_fold_left_append_merge<A, B>(s1: Seq<A>, s2: Seq<A>, f: spec_fn(A) -> Seq<B>)
    ensures flatten(s1 + s2, f) == flatten(s1, f) + flatten(s2, f),
{
    lemma_alt_split(s1, s2, Seq::empty(), f);
    lemma_alt_prefix(s2, flatten(s1, f), f);
}

} // verus!
