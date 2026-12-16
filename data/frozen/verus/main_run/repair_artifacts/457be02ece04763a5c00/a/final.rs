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
    s1: Seq<A>,
    s2: Seq<A>,
    eq: spec_fn(A, A) -> bool,
    init: B,
    f: spec_fn(B, A) -> B,
    g: spec_fn(B, A) -> B,
)
    requires
        s1.len() == s2.len(),
        (forall|i: int| 0 <= i < s1.len() ==> eq(s1[i], s2[i])),
        (forall|b: B, a1: A, a2: A| #[trigger] eq(a1, a2) ==> #[trigger] f(b, a1) == g(b, a2)),
    ensures
        s1.fold_left(init, f) == s2.fold_left(init, g),
{
    lemma_fold_prefix(s1, s2, eq, init, f, g, s1.len() as int);
    assert(s1.subrange(0, s1.len() as int) =~= s1);
    assert(s2.subrange(0, s1.len() as int) =~= s2);
}

proof fn lemma_fold_prefix<A, B>(s1: Seq<A>, s2: Seq<A>, eq: spec_fn(A, A) -> bool,
    init: B, f: spec_fn(B, A) -> B, g: spec_fn(B, A) -> B, i: int)
    requires
        s1.len() == s2.len(),
        0 <= i <= s1.len(),
        forall|j: int| 0 <= j < s1.len() ==> eq(s1[j], s2[j]),
        forall|b: B, a1: A, a2: A| #[trigger] eq(a1, a2) ==> #[trigger] f(b, a1) == g(b, a2),
    ensures
        s1.subrange(0, i).fold_left(init, f) == s2.subrange(0, i).fold_left(init, g),
    decreases i,
{
    let p1 = s1.subrange(0, i);
    let p2 = s2.subrange(0, i);
    reveal(Seq::fold_left);
    if i > 0 {
        lemma_fold_prefix(s1, s2, eq, init, f, g, i - 1);
        assert(p1.drop_last() =~= s1.subrange(0, i - 1));
        assert(p2.drop_last() =~= s2.subrange(0, i - 1));
        assert(p1.last() == s1[i - 1]);
        assert(p2.last() == s2[i - 1]);
        assert(eq(s1[i - 1], s2[i - 1]));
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
