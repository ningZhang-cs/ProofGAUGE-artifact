use vstd::prelude::*;
fn main() {}
verus! {

proof fn fold_with_prefix<A, B>(s: Seq<A>, prefix: Seq<B>, f: spec_fn(A) -> Seq<B>)
    ensures
        s.fold_left(prefix, |acc: Seq<B>, a: A| acc + f(a))
            == prefix + s.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(prefix + Seq::<B>::empty() =~= prefix);
    } else {
        fold_with_prefix(s.drop_last(), prefix, f);
        let left = s.drop_last().fold_left(Seq::<B>::empty(), |acc: Seq<B>, a: A| acc + f(a));
        assert((prefix + left) + f(s.last()) =~= prefix + (left + f(s.last())));
    }
}

// Flatten by consuming the input from the front.
pub open spec fn flatten<A, B>(s: Seq<A>, f: spec_fn(A) -> Seq<B>) -> Seq<B> {
    s.fold_left_alt(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a))
}

proof fn fold_alt_with_prefix<A, B>(s: Seq<A>, prefix: Seq<B>, f: spec_fn(A) -> Seq<B>)
    ensures
        s.fold_left_alt(prefix, |acc: Seq<B>, a: A| acc + f(a))
            == prefix + flatten(s, f),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(prefix + Seq::<B>::empty() =~= prefix);
    } else {
        fold_alt_with_prefix(s.drop_first(), prefix + f(s.first()), f);
        fold_alt_with_prefix(s.drop_first(), f(s.first()), f);
        assert(Seq::<B>::empty() + f(s.first()) =~= f(s.first()));
        assert((prefix + f(s.first())) + flatten(s.drop_first(), f)
            =~= prefix + (f(s.first()) + flatten(s.drop_first(), f)));
    }
}

pub proof fn lemma_fold_left_append_merge<A, B>(s1: Seq<A>, s2: Seq<A>, f: spec_fn(A) -> Seq<B>)
    ensures flatten(s1 + s2, f) == flatten(s1, f) + flatten(s2, f),
    decreases s1.len(),
{
    if s1.len() == 0 {
        assert(s1 =~= Seq::<A>::empty());
        assert(Seq::<B>::empty() + flatten(s2, f) =~= flatten(s2, f));
    } else {
        lemma_fold_left_append_merge(s1.drop_first(), s2, f);
        assert((s1 + s2).drop_first() =~= s1.drop_first() + s2);
        fold_alt_with_prefix((s1 + s2).drop_first(), f(s1.first()), f);
        fold_alt_with_prefix(s1.drop_first(), f(s1.first()), f);
        assert(Seq::<B>::empty() + f(s1.first()) =~= f(s1.first()));
        assert((f(s1.first()) + flatten(s1.drop_first(), f)) + flatten(s2, f)
            =~= f(s1.first()) + (flatten(s1.drop_first(), f) + flatten(s2, f)));
    }
}

} // verus!
