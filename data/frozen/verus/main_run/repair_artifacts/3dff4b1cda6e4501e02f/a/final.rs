use vstd::prelude::*;

fn main() {}

verus!{

/* Seq::filter is an opaque spec function in vstd. It needs to be revealed in the proof code */

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |e: A| #![auto] s.contains(e) ==> !pred(e),
    ensures s.filter(pred).len() == 0, s.filter(pred) == Seq::<A>::empty(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        assert forall |e: A| rest.contains(e) implies !pred(e) by {
            let i = choose |i: int| 0 <= i < rest.len() && rest[i] == e;
            assert(s[i] == e);
            assert(s.contains(e));
        }
        seq_pred_false_on_all_elements_implies_empty_filter(rest, pred);
        assert(s.contains(s.last()));
        assert(!pred(s.last()));
    }
}

fn collect_nonpositive(input: &Vec<u64>) -> (output: Vec<u64>)
    ensures output@ == input@.filter(|x: u64| x == 0),
            output@.filter(|x: u64| x > 0) == Seq::<u64>::empty(),
{
    let mut output = Vec::new();
    let mut i = 0;
    while i < input.len()
        invariant
            0 <= i <= input.len(),
            output@ == input@.take(i as int).filter(|x: u64| x == 0),
            forall |j: int| 0 <= j < output@.len() ==> output@[j] == 0,
        decreases input.len() - i,
    {
        proof {
            let prev = input@.take(i as int);
            let next = input@.take(i as int + 1);
            assert(next =~= prev.push(input@[i as int]));
            assert(next.drop_last() =~= prev);
            assert(next.last() == input@[i as int]);
            reveal(Seq::filter);
        }
        if input[i] == 0 {
            output.push(input[i]);
        }
        i += 1;
    }
    proof {
        assert(input@.take(i as int) =~= input@);
        assert forall |e: u64| output@.contains(e) implies !(e > 0) by {
            let j = choose |j: int| 0 <= j < output@.len() && output@[j] == e;
        }
        seq_pred_false_on_all_elements_implies_empty_filter(output@, |x: u64| x > 0);
    }
    output
}


}
