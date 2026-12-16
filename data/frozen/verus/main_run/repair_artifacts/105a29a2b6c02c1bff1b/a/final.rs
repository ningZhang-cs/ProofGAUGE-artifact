use vstd::prelude::*;

fn main() {}

verus!{

// File: spec/utils.rs
spec fn seq_to_set_rec<A>(seq: Seq<A>) -> Set<A>
    decreases seq.len(),
    when seq.len() >= 0
    via seq_to_set_rec_decreases::<A>
{
    if seq.len() == 0 {
        Set::empty()
    } else {
        seq_to_set_rec(seq.drop_last()).insert(seq.last())
    }
}

#[via_fn]
proof fn seq_to_set_rec_decreases<A>(seq: Seq<A>) {
    if seq.len() == 0 {
    } else {
        assert(seq.drop_last().len() < seq.len());  // INCOMPLETENESS weird incompleteness again
    }
}

proof fn finite_by_length<A>(seq: Seq<A>)
    ensures seq_to_set_rec(seq).finite(),
    decreases seq.len(),
{
    if seq.len() > 0 {
        finite_by_length(seq.drop_last());
    }
}

proof fn seq_to_set_rec_is_finite<A>(seq: Seq<A>, extra: A)
    ensures
        seq_to_set_rec(seq).finite(),
        seq_to_set_rec(seq.push(extra)).finite(),
{
    finite_by_length(seq);
    finite_by_length(seq.push(extra));
}

fn duplicate_last(values: &mut Vec<u64>)
    ensures
        old(values)@.len() == 0 ==> values@ == old(values)@,
        old(values)@.len() > 0 ==> values@ == old(values)@.push(old(values)@.last()),
        seq_to_set_rec(values@).finite(),
{
    if values.len() > 0 {
        let last = values[values.len() - 1];
        proof { seq_to_set_rec_is_finite(values@, last); }
        values.push(last);
    } else {
        proof { finite_by_length(values@); }
    }
}


}
