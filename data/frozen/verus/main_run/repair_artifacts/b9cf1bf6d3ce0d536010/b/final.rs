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

proof fn seq_to_set_rec_contains<A>(seq: Seq<A>)
    ensures
        forall|a| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a),
        forall|i: int| 0 <= i < seq.len() ==> #[trigger] seq_to_set_rec(seq).contains(seq[i]),
{
    seq_to_set_rec_contains_helper(seq);
    assert forall|i: int| 0 <= i < seq.len() implies #[trigger] seq_to_set_rec(seq).contains(seq[i]) by {
        assert(seq.contains(seq[i]));
    }
}

proof fn seq_to_set_rec_contains_helper<A>(seq: Seq<A>)
    ensures
        forall|a| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a),
    decreases seq.len(),
{
    if seq.len() > 0 {
        seq_to_set_rec_contains_helper(seq.drop_last());
        assert(seq.drop_last().push(seq.last()) =~= seq);
        assert forall|a: A| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a) by {
            vstd::seq_lib::lemma_seq_contains_after_push(seq.drop_last(), seq.last(), a);
        }
    }
}

// Return the first matching position, or the sequence length when absent.
fn first_position(values: &Vec<u64>, needle: u64) -> (index: usize)
    ensures
        index <= values@.len(),
        index < values@.len() ==> values@[index as int] == needle,
        forall|j: int| 0 <= j < index ==> values@[j] != needle,
        index == values@.len() <==> !seq_to_set_rec(values@).contains(needle),
{
    let mut i = 0;
    while i < values.len() && values[i] != needle
        invariant
            i <= values@.len(),
            forall|j: int| 0 <= j < i ==> values@[j] != needle,
        decreases values.len() - i,
    {
        i += 1;
    }
    proof {
        seq_to_set_rec_contains(values@);
        if i == values@.len() {
            assert(!values@.contains(needle));
        } else {
            assert(values@[i as int] == needle);
            assert(values@.contains(needle));
        }
    }
    i
}

}
