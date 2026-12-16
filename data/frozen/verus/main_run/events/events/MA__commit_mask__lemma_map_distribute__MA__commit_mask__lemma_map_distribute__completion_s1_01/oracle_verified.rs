use vstd::prelude::*;

fn main() {}

verus! {

spec fn commit_mask_bit_spec(left: bool, right: bool, blocked: bool) -> bool {
    (left || right) && !blocked
}

// Merge two commit masks while clearing bits disabled by policy.
fn commit_mask_bit(left: bool, right: bool, blocked: bool) -> (out: bool)
    ensures out == commit_mask_bit_spec(left, right, blocked)
{
    (left || right) && !blocked
}

proof fn lemma_map_distribute<S,T>(s1: Set<S>, s2: Set<S>, blocked: Set<S>, f: spec_fn(S) -> T)
    ensures
        Set::new(|x: S| commit_mask_bit_spec(s1.contains(x), s2.contains(x), blocked.contains(x))).map(f)
            == s1.difference(blocked).map(f).union(s2.difference(blocked).map(f))
{
    let merged = Set::new(|x: S| commit_mask_bit_spec(s1.contains(x), s2.contains(x), blocked.contains(x)));
    let left = s1.difference(blocked);
    let right = s2.difference(blocked);
    assert(merged =~= left.union(right));
    assert forall |y: T| #[trigger] merged.map(f).contains(y) implies left.map(f).union(right.map(f)).contains(y) by {
        let x = choose |x: S| merged.contains(x) && f(x) == y;
        assert(left.contains(x) || right.contains(x));
    }
    assert forall |y: T| #[trigger] left.map(f).union(right.map(f)).contains(y) implies merged.map(f).contains(y) by {
        if left.map(f).contains(y) {
            let x = choose |x: S| left.contains(x) && f(x) == y;
            assert(merged.contains(x));
        } else {
            let x = choose |x: S| right.contains(x) && f(x) == y;
            assert(merged.contains(x));
        }
    }
    assert(merged.map(f) =~= left.map(f).union(right.map(f)));
}

}
