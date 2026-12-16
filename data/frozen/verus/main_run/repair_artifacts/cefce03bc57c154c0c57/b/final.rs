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

proof fn prefix_le<A, B>(s: Seq<A>, i: int, k: int, low: int, f: spec_fn(A) -> Seq<B>)
    requires 0 <= i <= k <= s.len() as int,
    ensures s.subrange(0, i).fold_left(low, |acc: int, x: A| acc + f(x).len())
        <= s.subrange(0, k).fold_left(low, |acc: int, x: A| acc + f(x).len()),
    decreases k - i,
{
    if i < k {
        prefix_le(s, i, k - 1, low, f);
        let prefix = s.subrange(0, k);
        lemma_seq_fold_left_sum_right(prefix, low, |x: A| f(x).len() as int);
        assert(prefix.subrange(0, prefix.len() - 1) =~= s.subrange(0, k - 1));
    }
}

pub proof fn lemma_seq_fold_left_append_len_int_le<A, B>(
    s: Seq<A>,
    i: int,
    low: int,
    f: spec_fn(A) -> Seq<B>,
)
    requires
        0 <= i <= s.len() as int,
        0 <= low,
    ensures
        s.fold_left(low, |acc: int, x: A| acc + f(x).len()) >= low,
        s.subrange(0, i).fold_left(low, |acc: int, x: A| acc + f(x).len()) >= low,
        s.fold_left(low, |acc: int, x: A| acc + f(x).len()) >= 0,
        s.subrange(0, i).fold_left(low, |acc: int, x: A| acc + f(x).len()) <= s.fold_left(
            low,
            |acc: int, x: A| acc + f(x).len(),
        ),
{
    lemma_seq_fold_left_sum_len_int_positive(s, low as nat, f);
    prefix_le(s, 0, i, low, f);
    prefix_le(s, 0, s.len() as int, low, f);
    prefix_le(s, i, s.len() as int, low, f);
    assert(s.subrange(0, 0) =~= Seq::<A>::empty());
    assert(s.subrange(0, s.len() as int) =~= s);
}

} // verus!
