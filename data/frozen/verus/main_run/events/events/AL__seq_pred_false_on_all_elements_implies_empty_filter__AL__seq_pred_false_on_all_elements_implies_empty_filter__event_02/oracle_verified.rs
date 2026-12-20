use vstd::prelude::*;

fn main() {}

verus!{

proof fn rejected_empty<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |e: A| #![auto] s.contains(e) ==> !pred(e),
    ensures s.filter(pred).len() == 0,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert forall |e: A| s.drop_last().contains(e) implies !pred(e) by {
            assert(s.contains(e));
        }
        rejected_empty(s.drop_last(), pred);
        assert(s.contains(s.last()));
    }
}

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |e: A| #![auto] s.contains(e) ==> !pred(e),
    ensures s.filter(pred).len() == 0, s.filter(pred) == Seq::<A>::empty(),
{
    rejected_empty(s, pred);
    assert(s.filter(pred) =~= Seq::<A>::empty());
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
            input@.take(i as int).lemma_filter_push(input@[i as int], |x: u64| x == 0);
            assert(input@.take((i + 1) as int) =~= input@.take(i as int).push(input@[i as int]));
        }
        if input[i] == 0 {
            output.push(input[i]);
        }
        i += 1;
    }
    proof {
        assert(input@.take(input.len() as int) =~= input@);
        assert forall |e: u64| output@.contains(e) implies !(e > 0) by {
            let j = choose |j: int| 0 <= j < output@.len() && output@[j] == e;
        }
        seq_pred_false_on_all_elements_implies_empty_filter(output@, |x: u64| x > 0);
    }
    output
}

}
