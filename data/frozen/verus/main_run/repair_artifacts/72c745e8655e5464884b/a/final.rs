use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn seq_filter_is_a_subset_of_original_seq<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        forall |e: A| s.filter(pred).contains(e) ==> #[trigger] s.contains(e),
        forall |i: int| 0 <= i < s.filter(pred).len() ==> s.contains(#[trigger] s.filter(pred)[i]), // 2nd form

{unimplemented!()}

/* Seq::filter is an opaque spec function. It needs to be revealed in proof code */

proof fn filter_no_duplicates_helper<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires s.no_duplicates(),
    ensures s.filter(pred).no_duplicates(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let prefix = s.drop_last();
        assert(prefix.no_duplicates());
        filter_no_duplicates_helper(prefix, pred);
        seq_filter_is_a_subset_of_original_seq(prefix, pred);
        assert(!prefix.contains(s.last()));
        assert(!prefix.filter(pred).contains(s.last()));
        if pred(s.last()) {
            assert(prefix.filter(pred).push(s.last()).no_duplicates());
        }
    }
}

pub proof fn seq_filter_preserves_no_duplicates<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires s.no_duplicates(),
    ensures
        s.filter(pred).no_duplicates(),
        s.filter(pred).len() <= s.len(),
{
    filter_no_duplicates_helper(s, pred);
}

pub open spec fn even_pred() -> spec_fn(u64) -> bool { |x: u64| x % 2 == 0 }

pub fn keep_even(s: &Vec<u64>) -> (out: Vec<u64>)
    requires s@.no_duplicates(),
    ensures
        out@ == s@.filter(even_pred()),
        out@.no_duplicates(),
{
    let mut out: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            out@ == s@.subrange(0, i as int).filter(even_pred()),
        decreases s.len() - i
    {
        proof {
            reveal(Seq::filter);
            let prefix = s@.subrange(0, i as int);
            let next = s@.subrange(0, i as int + 1);
            assert(next =~= prefix.push(s@[i as int]));
            assert(next.drop_last() =~= prefix);
            assert(next.last() == s@[i as int]);
        }
        if s[i] % 2 == 0 {
            out.push(s[i]);
        }
        i = i + 1;
    }
    proof {
        assert(s@.subrange(0, i as int) =~= s@);
        seq_filter_preserves_no_duplicates(s@, even_pred());
    }
    out
}

}
