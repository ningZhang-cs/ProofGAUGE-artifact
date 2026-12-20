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

pub proof fn seq_to_set_is_finite<A>(seq: Seq<A>)
    ensures
        seq_to_set(seq).finite(),
        forall|a: A| seq_to_set(seq).contains(a) <==> seq.contains(a),
    decreases seq.len(),
{
    seq_to_set_equal_rec(seq);
    seq_to_set_rec_is_finite(seq);
    if seq.len() > 0 {
        seq_to_set_is_finite(seq.drop_last());
        assert(seq == seq.drop_last().push(seq.last()));
        assert forall|a: A| seq_to_set(seq).contains(a) <==> seq.contains(a) by {
            assert(seq.contains(a) <==> (seq.drop_last().contains(a) || seq.last() == a));
            assert(seq_to_set(seq).contains(a) <==> (seq_to_set(seq.drop_last()).contains(a) || seq.last() == a));
        }
    } else {
        assert forall|a: A| seq_to_set(seq).contains(a) <==> seq.contains(a) by {
        }
    }
}


}
