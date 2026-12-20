use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_seq_fold_left_append_len_int<A, B>(
    s: Seq<A>,
    prefix: Seq<B>,
    f: spec_fn(A) -> Seq<B>,
    offset: int,
)
    ensures
        s.fold_left(prefix, |sb: Seq<B>, a: A| sb + f(a)).len() as int + offset
            == s.fold_left(prefix.len() as int + offset,
                |i: int, a: A| i + f(a).len() as int),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_seq_fold_left_append_len_int(s.drop_last(), prefix, f, offset);
    }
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
