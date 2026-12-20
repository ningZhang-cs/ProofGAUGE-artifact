use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn chunk_or_empty<B>(chunk: Option<Seq<B>>) -> Seq<B> {
    match chunk { Some(s) => s, None => Seq::empty() }
}

proof fn fold_with_prefix<A, B>(s: Seq<A>, prefix: Seq<B>, f: spec_fn(A) -> Option<Seq<B>>)
    ensures
        s.fold_left(prefix, |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a)))
            == prefix + s.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a))),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(prefix + Seq::<B>::empty() =~= prefix);
    } else {
        fold_with_prefix(s.drop_last(), prefix, f);
        let left = s.drop_last().fold_left(Seq::<B>::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a)));
        assert((prefix + left) + chunk_or_empty(f(s.last())) =~= prefix + (left + chunk_or_empty(f(s.last()))));
    }
}

pub proof fn lemma_fold_left_append_merge<A, B>(s1: Seq<A>, s2: Seq<A>, f: spec_fn(A) -> Option<Seq<B>>)
    ensures
        (s1 + s2).fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a))) == s1.fold_left(
            Seq::empty(),
            |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a)),
        ) + s2.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a))),
    decreases s2.len(),
{
    let op = |acc: Seq<B>, a: A| acc + chunk_or_empty(f(a));
    let s = s1 + s2;
    assert(s.subrange(0, s1.len() as int) =~= s1);
    assert(s.subrange(s1.len() as int, s.len() as int) =~= s2);
    s.lemma_fold_left_split(Seq::<B>::empty(), op, s1.len() as int);
    fold_with_prefix(s2, s1.fold_left(Seq::<B>::empty(), op), f);
}

} // verus!
