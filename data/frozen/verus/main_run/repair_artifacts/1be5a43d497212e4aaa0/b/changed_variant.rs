use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_seq_fold_left_sum_len_int_positive<A, B>(
    s: Seq<A>, low: int, f: spec_fn(A) -> Seq<B>,
)
    ensures
        s.fold_left(low, |acc: int, x: A| acc + f(x).len()) >= low,
        low >= 0 ==> s.fold_left(low, |acc: int, x: A| acc + f(x).len()) >= 0,
{
    helper(s, low, f);
}

proof fn helper<A, B>(s: Seq<A>, low: nat, f: spec_fn(A) -> Seq<B>)
    ensures s.fold_left(low as int, |acc: int, x: A| acc + f(x).len()) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        helper(s.drop_last(), low, f);
    }
}

} // verus!
