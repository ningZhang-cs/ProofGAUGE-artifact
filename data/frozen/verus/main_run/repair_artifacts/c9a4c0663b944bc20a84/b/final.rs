use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_seq_fold_left_sum_len_int_positive<A, B>(
    s: Seq<A>, low: nat, f: spec_fn(A) -> Seq<B>,
)
    ensures
        s.fold_left(low as int, |acc: int, x: A| acc + f(x).len()) >= low as int,
{
    helper(s, low, f);
}

proof fn helper<A, B>(s: Seq<A>, low: nat, f: spec_fn(A) -> Seq<B>)
    ensures s.fold_left(low as int, |acc: int, x: A| acc + f(x).len()) >= low as int,
    decreases s.len(),
{
    if s.len() > 0 {
        helper(s.drop_last(), low, f);
    }
}

} // verus!
