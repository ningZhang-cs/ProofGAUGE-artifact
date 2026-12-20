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


spec fn clipped_suffix<A>(seq: Seq<A>, start: int) -> Seq<A> {
    if start <= 0 { seq }
    else if start >= seq.len() { Seq::empty() }
    else { seq.subrange(start, seq.len() as int) }
}

proof fn seq_to_set_rec_contains<A>(seq: Seq<A>, start: int)
    ensures
        forall|a| #[trigger] clipped_suffix(seq, start).contains(a) <==> seq_to_set_rec(clipped_suffix(seq, start)).contains(a),
{
    seq_to_set_rec_contains_induct(clipped_suffix(seq, start));
}

proof fn seq_to_set_rec_contains_induct<A>(seq: Seq<A>)
    ensures forall|a| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a),
    decreases seq.len(),
{
    if seq.len() == 0 {
        assert(seq =~= Seq::<A>::empty());
    } else {
        seq_to_set_rec_contains_induct(seq.drop_last());
        assert(seq =~= seq.drop_last().push(seq.last()));
        assert forall|a: A| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a) by {
            vstd::seq_lib::lemma_seq_contains_after_push(seq.drop_last(), seq.last(), a);
        }
    }
}

}
