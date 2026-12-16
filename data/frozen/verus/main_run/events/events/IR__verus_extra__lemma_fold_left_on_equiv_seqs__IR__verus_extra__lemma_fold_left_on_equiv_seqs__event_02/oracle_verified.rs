use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn byte_seen(seen: bool, byte: u8) -> bool { seen || byte != 0 }
pub open spec fn canonical_seen(seen: bool, byte: u8) -> bool { seen || byte == 1 }

pub fn observe_byte(seen: bool, byte: u8) -> (out: bool)
    ensures out == byte_seen(seen, byte),
{
    seen || byte != 0
}

pub proof fn lemma_fold_left_on_equiv_seqs<A, B>(
    s1: Seq<A>, s2: Seq<A>, eq: spec_fn(A, A) -> bool,
    init: B, f: spec_fn(B, A) -> B, g: spec_fn(B, A) -> B,
)
    requires
        s1.len() == s2.len(),
        (forall|i: int| 0 <= i < s1.len() ==> eq(s1[i], s2[i])),
        (forall|b: B, a1: A, a2: A| #[trigger] eq(a1, a2) ==> #[trigger] f(b, a1) == g(b, a2)),
    ensures
        s1.fold_left(init, f) == s2.fold_left(init, g),
    decreases s1.len(),
{
    if s1.len() > 0 {
        lemma_fold_left_on_equiv_seqs(s1.drop_last(), s2.drop_last(), eq, init, f, g);
    }
}

pub proof fn lemma_observation_agrees(raw: Seq<u8>, canonical: Seq<u8>, init: bool)
    requires
        raw.len() == canonical.len(),
        forall|i: int| 0 <= i < raw.len() ==> (raw[i] != 0) == (canonical[i] == 1),
    ensures
        raw.fold_left(init, |b: bool, a: u8| byte_seen(b, a)) == canonical.fold_left(init, |b: bool, a: u8| canonical_seen(b, a)),
{
    lemma_fold_left_on_equiv_seqs(raw, canonical, |a: u8, b: u8| (a != 0) == (b == 1), init, |b: bool, a: u8| byte_seen(b, a), |b: bool, a: u8| canonical_seen(b, a));
}

} // verus!
