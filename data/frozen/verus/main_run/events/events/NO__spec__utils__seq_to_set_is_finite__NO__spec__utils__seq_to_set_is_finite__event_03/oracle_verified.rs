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

pub open spec fn clamped_prefix<A>(seq: Seq<A>, end: int) -> Seq<A> {
    if end <= 0 { Seq::empty() }
    else if end >= seq.len() { seq }
    else { seq.take(end) }
}

pub proof fn seq_to_set_is_finite<A>(seq: Seq<A>, end: int)
    ensures
        seq_to_set(seq).finite(),
        seq_to_set(clamped_prefix(seq, end)).finite(),
        end <= 0 ==> clamped_prefix(seq, end) == Seq::<A>::empty(),
        end >= seq.len() ==> clamped_prefix(seq, end) == seq,
{
    seq_to_set_equal_rec(seq);
    seq_to_set_rec_is_finite(seq);
    seq_to_set_equal_rec(clamped_prefix(seq, end));
    seq_to_set_rec_is_finite(clamped_prefix(seq, end));
    if end >= seq.len() && end <= 0 {
        assert(seq.len() == 0);
        assert(seq =~= Seq::<A>::empty());
    }
}


}
