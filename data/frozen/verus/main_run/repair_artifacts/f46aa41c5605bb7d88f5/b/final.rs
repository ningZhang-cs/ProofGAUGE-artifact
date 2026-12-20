use vstd::prelude::*;

fn main() {}

verus!{

// File: spec/utils.rs
spec fn seq_to_set_rec<A>(seq: Seq<Option<A>>) -> Set<A>
    decreases seq.len(),
    when seq.len() >= 0
    via seq_to_set_rec_decreases::<A>
{
    if seq.len() == 0 {
        Set::empty()
    } else {
        match seq.last() {
            Some(value) => seq_to_set_rec(seq.drop_last()).insert(value),
            None => seq_to_set_rec(seq.drop_last()),
        }
    }
}

#[via_fn]
proof fn seq_to_set_rec_decreases<A>(seq: Seq<Option<A>>) {
    if seq.len() == 0 {
    } else {
        assert(seq.drop_last().len() < seq.len());  // INCOMPLETENESS weird incompleteness again
    }
}

proof fn seq_to_set_rec_is_finite<A>(seq: Seq<Option<A>>)
    ensures
        seq_to_set_rec(seq).finite(),
{
    finite_by_length(seq);
}

proof fn finite_by_length<A>(seq: Seq<Option<A>>)
    ensures seq_to_set_rec(seq).finite(),
    decreases seq.len(),
{
    if seq.len() > 0 {
        finite_by_length(seq.drop_last());
    }
}


}
