use vstd::prelude::*;
fn main() {}
verus! {

#[verifier::external_body]
pub proof fn lemma_seq_fold_left_sum_right<A>(s: Seq<A>, low: int, f: spec_fn(A) -> int)
    requires
        s.len() > 0,
    ensures
        s.subrange(0, s.len() - 1).fold_left(low, |b: int, a: A| b + f(a)) + f(s[s.len() - 1])
            == s.fold_left(low, |b: int, a: A| b + f(a)),
{
    unimplemented!()
}

#[verifier::external_body]
pub proof fn lemma_seq_fold_left_sum_len_int_positive<A, B>(
    s: Seq<A>,
    low: nat,
    f: spec_fn(A) -> Seq<B>,
)
    ensures
        s.fold_left(low as int, |acc: int, x: A| acc + f(x).len()) >= 0,
    decreases s.len(),
{
    unimplemented!()
}

pub open spec fn prefix_end(i: int, len: int) -> int {
    if i < len { i } else { len }
}

pub fn clamp_prefix_index(i: usize, len: usize) -> (end: usize)
    ensures end as int == prefix_end(i as int, len as int),
{
    if i < len { i } else { len }
}

pub proof fn lemma_seq_fold_left_append_len_int_le<A, B>(
    s: Seq<A>,
    i: int,
    low: int,
    f: spec_fn(A) -> Seq<B>,
)
    requires
        0 <= i,
        0 <= low,
    ensures
        s.fold_left(low, |acc: int, x: A| acc + f(x).len()) >= 0,
        s.subrange(0, prefix_end(i, s.len() as int)).fold_left(low, |acc: int, x: A| acc + f(x).len()) <= s.fold_left(
            low,
            |acc: int, x: A| acc + f(x).len(),
        ),
{
    lemma_seq_fold_left_sum_len_int_positive(s, low as nat, f);
    let end = prefix_end(i, s.len() as int);
    lemma_fold_len_at_least_initial(s.subrange(end, s.len() as int),
        s.subrange(0, end).fold_left(low, |acc: int, x: A| acc + f(x).len()), f);
    s.lemma_fold_left_split(low, |acc: int, x: A| acc + f(x).len(), end);
}

proof fn lemma_fold_len_at_least_initial<A, B>(s: Seq<A>, low: int, f: spec_fn(A) -> Seq<B>)
    ensures s.fold_left(low, |acc: int, x: A| acc + f(x).len()) >= low,
    decreases s.len(),
{
    if s.len() == 0 {
        reveal(Seq::fold_left);
    } else {
        let prefix = s.subrange(0, s.len() - 1);
        lemma_fold_len_at_least_initial(prefix, low, f);
        lemma_seq_fold_left_sum_right(s, low, |x: A| f(x).len() as int);
    }
}

} // verus!
