use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_seq_fold_left_sum_le<A>(s: Seq<A>, init: int, high: int, last_high: int, f: spec_fn(A) -> int)
    requires
        forall|i: int| 0 <= i < s.len() - 1 ==> f(s[i]) <= high,
        s.len() > 0 ==> f(s[s.len() - 1]) <= last_high,
    ensures
        s.fold_left(init, |acc: int, x: A| acc + f(x)) <=
            if s.len() == 0 { init } else { init + (s.len() - 1) * high + last_high },
    decreases s.len(),
{
}

} // verus!
