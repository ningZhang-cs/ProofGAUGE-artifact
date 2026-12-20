use vstd::prelude::*;
fn main() {}
verus! {

proof fn fold_with_prefix<A, B>(s: Seq<A>, prefix: Seq<B>, f: spec_fn(A) -> Seq<B>)
    ensures
        s.fold_left(prefix, |acc: Seq<B>, a: A| acc + f(a))
            == prefix + s.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(prefix + Seq::<B>::empty() =~= prefix);
    } else {
        fold_with_prefix(s.drop_last(), prefix, f);
        let left = s.drop_last().fold_left(Seq::<B>::empty(), |acc: Seq<B>, a: A| acc + f(a));
        assert((prefix + left) + f(s.last()) =~= prefix + (left + f(s.last())));
    }
}

proof fn lemma_fold_left_append_pair<A, B>(s1: Seq<A>, s2: Seq<A>, f: spec_fn(A) -> Seq<B>)
    ensures
        (s1 + s2).fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)) == s1.fold_left(
            Seq::empty(),
            |acc: Seq<B>, a: A| acc + f(a),
        ) + s2.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)),
{
    let op = |acc: Seq<B>, a: A| acc + f(a);
    let s = s1 + s2;
    assert(s.subrange(0, s1.len() as int) =~= s1);
    assert(s.subrange(s1.len() as int, s.len() as int) =~= s2);
    s.lemma_fold_left_split(Seq::<B>::empty(), op, s1.len() as int);
    fold_with_prefix(s2, s1.fold_left(Seq::<B>::empty(), op), f);
}

pub open spec fn one(x: u8) -> Seq<u8> { seq![x] }
pub proof fn lemma_fold_left_append_merge<A, B>(s1: Seq<A>, s2: Seq<A>, s3: Seq<A>, f: spec_fn(A) -> Seq<B>)
    ensures
        (s1 + s2 + s3).fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)) == s1.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)) + s2.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)) + s3.fold_left(Seq::empty(), |acc: Seq<B>, a: A| acc + f(a)),
{
    lemma_fold_left_append_pair(s1, s2, f);
    lemma_fold_left_append_pair(s1 + s2, s3, f);
    let op = |acc: Seq<B>, a: A| acc + f(a);
    assert((s1.fold_left(Seq::<B>::empty(), op) + s2.fold_left(Seq::<B>::empty(), op)) + s3.fold_left(Seq::<B>::empty(), op) =~= s1.fold_left(Seq::<B>::empty(), op) + s2.fold_left(Seq::<B>::empty(), op) + s3.fold_left(Seq::<B>::empty(), op));
}
// Concatenate a header, payload and trailer into a single buffer.
pub fn join_three(a: &Vec<u8>, b: &Vec<u8>, c: &Vec<u8>) -> (out: Vec<u8>)
    ensures out@ == (a@ + b@ + c@).fold_left(Seq::empty(), |acc: Seq<u8>, x: u8| acc + one(x)),
            out@ == a@.fold_left(Seq::empty(), |acc: Seq<u8>, x: u8| acc + one(x)) + b@.fold_left(Seq::empty(), |acc: Seq<u8>, x: u8| acc + one(x)) + c@.fold_left(Seq::empty(), |acc: Seq<u8>, x: u8| acc + one(x)),
{
    let mut out = Vec::new();
    let mut i = 0;
    while i < a.len()
        invariant i <= a.len(), out@ == a@.subrange(0, i as int),
        decreases a.len() - i,
    { out.push(a[i]); i = i + 1; }
    let mut j = 0;
    while j < b.len()
        invariant j <= b.len(), out@ == a@ + b@.subrange(0, j as int),
        decreases b.len() - j,
    { out.push(b[j]); j = j + 1; }
    let mut k = 0;
    while k < c.len()
        invariant k <= c.len(), out@ == a@ + b@ + c@.subrange(0, k as int),
        decreases c.len() - k,
    { out.push(c[k]); k = k + 1; }
    proof {
        lemma_fold_left_append_merge(a@, b@, c@, |x: u8| one(x));
        lemma_identity(a@); lemma_identity(b@); lemma_identity(c@); lemma_identity(a@ + b@ + c@);
    }
    out
}
proof fn lemma_identity(s: Seq<u8>)
    ensures s.fold_left(Seq::empty(), |acc: Seq<u8>, x: u8| acc + one(x)) == s,
    decreases s.len(),
{
    if s.len() > 0 { lemma_identity(s.drop_last()); }
}

} // verus!
