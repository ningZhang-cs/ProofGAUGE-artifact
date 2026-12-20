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
        seq_to_set_rec(seq.subrange(1, seq.len() as int)).insert(seq[0])
    }
}

#[via_fn]
proof fn seq_to_set_rec_decreases<A>(seq: Seq<A>) {
    if seq.len() == 0 {
    } else {
        assert(seq.subrange(1, seq.len() as int).len() < seq.len());  // INCOMPLETENESS weird incompleteness again
    }
}

proof fn seq_to_set_rec_contains<A>(seq: Seq<A>)
    ensures
        forall|a| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a),
{
    seq_to_set_rec_contains_helper(seq);
}

proof fn seq_to_set_rec_contains_helper<A>(seq: Seq<A>)
    ensures
        forall|a| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a),
    decreases seq.len(),
{
    if seq.len() > 0 {
        let suffix = seq.subrange(1, seq.len() as int);
        seq_to_set_rec_contains_helper(suffix);
        assert forall|a: A| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a) by {
            if seq.contains(a) {
                let i = choose|i: int| 0 <= i < seq.len() && seq[i] == a;
                if i > 0 {
                    assert(suffix[i - 1] == a);
                    assert(suffix.contains(a));
                }
            }
            if suffix.contains(a) {
                let i = choose|i: int| 0 <= i < suffix.len() && suffix[i] == a;
                assert(seq[i + 1] == a);
                assert(seq.contains(a));
            }
            if seq[0] == a {
                assert(seq.contains(a));
            }
        }
    }
}

}
