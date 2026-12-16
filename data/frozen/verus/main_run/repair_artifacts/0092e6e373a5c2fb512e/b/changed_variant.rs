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
    assert forall|y: T| s1.union(s2).map(f).contains(y) <==> s1.map(f).union(s2.map(f)).contains(y) by {
        if s1.union(s2).map(f).contains(y) {
            let x = choose|x: S| s1.union(s2).contains(x) && y == f(x);
            if s1.contains(x) {
                assert(s1.map(f).contains(y));
            } else {
                assert(s2.contains(x));
                assert(s2.map(f).contains(y));
            }
        }
        if s1.map(f).union(s2.map(f)).contains(y) {
            if s1.map(f).contains(y) {
                let x = choose|x: S| s1.contains(x) && y == f(x);
                assert(s1.union(s2).contains(x));
                assert(s1.union(s2).map(f).contains(y));
            } else {
                let x = choose|x: S| s2.contains(x) && y == f(x);
                assert(s1.union(s2).contains(x));
                assert(s1.union(s2).map(f).contains(y));
            }
        }
    }
    assert(s1.union(s2).map(f) =~= s1.map(f).union(s2.map(f)));
}

}
