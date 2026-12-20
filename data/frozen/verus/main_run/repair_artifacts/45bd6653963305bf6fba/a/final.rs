use vstd::prelude::*;
fn main() {}
verus! {

proof fn fold_sum_nonnegative<A, B>(s: Seq<A>, low: nat, f: spec_fn(A) -> Seq<B>)
    ensures
        s.fold_left(low as int, |acc: int, x: A| acc + f(x).len()) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        fold_sum_nonnegative(s.drop_last(), low, f);
    }
    reveal(Seq::fold_left);
}

pub open spec fn encoded_len<B>(payload: Seq<B>) -> nat {
    (payload.len() + 1) as nat
}

pub fn encoded_entry_len(bytes: &Vec<u8>) -> (n: usize)
    requires bytes.len() < usize::MAX,
    ensures n == encoded_len(bytes@),
{
    bytes.len() + 1
}

pub proof fn lemma_seq_fold_left_sum_len_int_positive<A, B>(
    s: Seq<A>,
    low: nat,
    f: spec_fn(A) -> Seq<B>,
)
    ensures
        s.fold_left(low as int, |acc: int, x: A| acc + encoded_len(f(x))) >= low as int + s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_seq_fold_left_sum_len_int_positive(s.drop_last(), low, f);
    }
    reveal(Seq::fold_left);
}

} // verus!
