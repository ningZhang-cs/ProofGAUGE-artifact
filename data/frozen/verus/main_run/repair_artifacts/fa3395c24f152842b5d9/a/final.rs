use vstd::prelude::*;
fn main() {}
verus! {

// Encode one chunk with a trailing delimiter, matching the fold below.
pub fn decorate_chunk(mut chunk: Vec<u8>, marker: u8) -> (out: Vec<u8>)
    requires chunk.len() < usize::MAX,
    ensures out@ == chunk@ + seq![marker],
{
    chunk.push(marker);
    chunk
}

pub proof fn lemma_seq_fold_left_append_len_int<A, B>(
    s: Seq<A>,
    prefix: Seq<B>,
    f: spec_fn(A) -> Seq<B>,
    marker: B,
)
    ensures
        s.fold_left(prefix, |sb: Seq<B>, a: A| sb + f(a) + seq![marker]).len() as int
            == s.fold_left(prefix.len() as int, |i: int, a: A| i + f(a).len() as int + 1),
{
    lemma_fold_len_induct(s, prefix, f, marker);
}

proof fn lemma_fold_len_induct<A, B>(s: Seq<A>, prefix: Seq<B>, f: spec_fn(A) -> Seq<B>, marker: B)
    ensures
        s.fold_left(prefix, |sb: Seq<B>, a: A| sb + f(a) + seq![marker]).len() as int
            == s.fold_left(prefix.len() as int, |i: int, a: A| i + f(a).len() as int + 1),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_fold_len_induct(s.drop_last(), prefix, f, marker);
    }
}

} // verus!
