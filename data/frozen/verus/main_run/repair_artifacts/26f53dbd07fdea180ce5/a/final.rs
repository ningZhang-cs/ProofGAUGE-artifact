use vstd::prelude::*;

fn main() {}

verus!{

// File: spec/utils.rs
pub open spec fn seq_to_set<A>(seq: Seq<A>) -> Set<A> {
    Set::new(|a: A| seq.contains(a))
}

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

#[verifier::external_body]
proof fn seq_to_set_rec_is_finite<A>(seq: Seq<A>)
    ensures
        seq_to_set_rec(seq).finite(),
    decreases seq.len(),
{ unimplemented!()}

#[verifier::external_body]
proof fn seq_to_set_equal_rec<A>(seq: Seq<A>)
    ensures
        seq_to_set(seq) == seq_to_set_rec(seq),
{ unimplemented!()}

pub proof fn seq_to_set_is_finite<A>(seq: Seq<A>)
    ensures
        seq_to_set(seq).finite(),
        seq_to_set(seq).len() <= seq.len(),
    decreases seq.len(),
{
    seq_to_set_rec_is_finite(seq);
    seq_to_set_equal_rec(seq);
    if seq.len() == 0 {
        assert(seq_to_set_rec(seq) == Set::<A>::empty());
    } else {
        let prefix = seq.drop_last();
        seq_to_set_is_finite(prefix);
        seq_to_set_equal_rec(prefix);
        assert(seq_to_set_rec(seq) == seq_to_set_rec(prefix).insert(seq.last()));
        assert(prefix.len() + 1 == seq.len());
    }
}


}
