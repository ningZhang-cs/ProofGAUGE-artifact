use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_seq_fold_left_sum_le<A>(s: Seq<A>, init: int, high: int, f: spec_fn(A) -> int, count: int)
    requires
        0 <= count <= s.len(),
        forall|i: int| 0 <= i < count ==> f(s[i]) <= high,
    ensures
        s.subrange(0, count).fold_left(init, |acc: int, x: A| acc + f(x)) <= init + count * high,
    decreases count,
{
    let prefix = s.subrange(0, count);
    assert forall|i: int| 0 <= i < prefix.len() implies f(prefix[i]) <= high by {
        assert(prefix[i] == s[i]);
    }
    lemma_sum_bound(prefix, init, high, f);
}

proof fn lemma_sum_bound<A>(s: Seq<A>, init: int, high: int, f: spec_fn(A) -> int)
    requires forall|i: int| 0 <= i < s.len() ==> f(s[i]) <= high,
    ensures s.fold_left(init, |acc: int, x: A| acc + f(x)) <= init + s.len() * high,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies f(t[i]) <= high by {
            assert(t[i] == s[i]);
        }
        lemma_sum_bound(t, init, high, f);
        assert(s.last() == s[(s.len() - 1) as int]);
        assert(s.len() as int * high == t.len() as int * high + high) by (nonlinear_arith)
            requires s.len() as int == t.len() as int + 1;
    }
}

pub open spec fn value(x: u64) -> int { x as int }

pub fn sum_bounded_prefix(values: &Vec<u64>, count: usize, high: u64) -> (sum: u64)
    requires
        count <= values.len(),
        forall|i: int| 0 <= i < count ==> values@[i] <= high,
        count as int * high as int <= u64::MAX,
    ensures
        sum as int == values@.subrange(0, count as int).fold_left(0int, |acc: int, x: u64| acc + value(x)),
        sum as int <= count as int * high as int,
{
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count <= values.len(),
            forall|j: int| 0 <= j < count ==> values@[j] <= high,
            count as int * high as int <= u64::MAX,
            sum as int == values@.subrange(0, i as int).fold_left(0int, |acc: int, x: u64| acc + value(x)),
        decreases count - i,
    {
        proof {
            assert((|acc: int, x: u64| acc + (|y: u64| value(y))(x)) =~= (|acc: int, x: u64| acc + value(x)));
            lemma_seq_fold_left_sum_le(values@, 0, high as int, |x: u64| value(x), (i + 1) as int);
            let p = values@.subrange(0, (i + 1) as int);
            assert(p.drop_last() =~= values@.subrange(0, i as int));
            assert(p.last() == values@[i as int]);
            assert((i + 1) as int * high as int <= count as int * high as int) by (nonlinear_arith)
                requires i < count, high >= 0;
        }
        sum = sum + values[i];
        i = i + 1;
    }
    proof {
        assert((|acc: int, x: u64| acc + (|y: u64| value(y))(x)) =~= (|acc: int, x: u64| acc + value(x)));
        lemma_seq_fold_left_sum_le(values@, 0, high as int, |x: u64| value(x), count as int); }
    sum
}

} // verus!
