use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn expanded_len<A, B>(s: Seq<A>, f: spec_fn(A) -> Seq<B>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { expanded_len(s.drop_last(), f) + f(s.last()).len() as int }
}

pub proof fn lemma_seq_fold_left_append_len_int<A, B>(
    s: Seq<A>,
    prefix: Seq<B>,
    f: spec_fn(A) -> Seq<B>,
)
    ensures
        s.fold_left(prefix, |sb: Seq<B>, a: A| sb + f(a)).len() as int
            == prefix.len() as int + expanded_len(s, f),
{
    lemma_fold_len_induct(s, prefix, f);
}

proof fn lemma_fold_len_induct<A, B>(s: Seq<A>, prefix: Seq<B>, f: spec_fn(A) -> Seq<B>)
    ensures
        s.fold_left(prefix, |sb: Seq<B>, a: A| sb + f(a)).len() as int
            == s.fold_left(prefix.len() as int, |i: int, a: A| i + f(a).len() as int),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_fold_len_induct(s.drop_last(), prefix, f);
    }
}

} // verus!
