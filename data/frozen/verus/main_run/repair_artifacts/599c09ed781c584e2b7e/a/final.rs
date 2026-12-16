use vstd::prelude::*;

fn main() {}

verus!{

// File: spec/utils.rs
pub open spec fn seq_to_set<A>(seq: Seq<A>) -> Set<A> {
    seq_to_set_rec(seq)
}

pub open spec fn seq_to_set_rec<A>(seq: Seq<A>) -> Set<A>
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

proof fn seq_to_set_rec_contains<A>(seq: Seq<A>, a: A)
    ensures
        seq_to_set_rec(seq).contains(a) <==> seq.contains(a),
    decreases seq.len(),
{
    if seq.len() > 0 {
        seq_to_set_rec_contains(seq.drop_last(), a);
        assert(seq =~= seq.drop_last().push(seq.last()));
    }
}

pub proof fn seq_to_set_is_finite<A>(seq: Seq<A>)
    ensures
        seq_to_set(seq).finite(),
        forall|a: A| seq_to_set(seq).contains(a) <==> seq.contains(a),
{
    seq_to_set_rec_is_finite(seq);
    seq_to_set_equal_rec(seq);
    assert forall|a: A| seq_to_set(seq).contains(a) <==> seq.contains(a) by {
        seq_to_set_rec_contains(seq, a);
    }
}


}
