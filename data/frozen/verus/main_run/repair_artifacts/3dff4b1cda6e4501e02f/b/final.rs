use vstd::prelude::*;

fn main() {}

verus!{

proof fn seq_pred_false_on_all_elements_implies_empty_filter<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires forall |e: A| #![auto] s.contains(e) ==> !pred(e),
    ensures s.filter(pred).len() == 0, s.filter(pred) == Seq::<A>::empty(),
{
    reveal(Seq::filter);
    if s.filter(pred).len() > 0 {
        let e = s.filter(pred)[0];
        assert(s.filter(pred).contains(e));
        s.lemma_filter_contains_rev(pred, e);
        s.lemma_filter_pred(pred, 0);
        assert(!pred(e));
        assert(pred(e));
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
            let prefix = input@.take(i as int);
            let next = input@.take((i + 1) as int);
            assert(next =~= prefix.push(input@[i as int]));
            assert(next.drop_last() =~= prefix);
            assert(next.last() == input@[i as int]);
            reveal(Seq::filter);
            assert(next.filter(|x: u64| x == 0) ==
                if input@[i as int] == 0 {
                    prefix.filter(|x: u64| x == 0).push(input@[i as int])
                } else {
                    prefix.filter(|x: u64| x == 0)
                });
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
            assert(output@[j] == 0);
        }
        seq_pred_false_on_all_elements_implies_empty_filter(output@, |x: u64| x > 0);
    }
    output
}

}
