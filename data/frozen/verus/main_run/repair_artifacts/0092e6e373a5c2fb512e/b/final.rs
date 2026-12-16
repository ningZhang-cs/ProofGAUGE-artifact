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
    let a = s1.difference(blocked);
    let b = s2.difference(blocked);
    let merged = Set::new(|x: S| commit_mask_bit_spec(s1.contains(x), s2.contains(x), blocked.contains(x)));
    assert(merged =~= a.union(b));
    assert forall|y: T| a.union(b).map(f).contains(y) <==> a.map(f).union(b.map(f)).contains(y) by {
        if a.union(b).map(f).contains(y) {
            let x = choose|x: S| a.union(b).contains(x) && y == f(x);
            if a.contains(x) {
                assert(a.map(f).contains(y));
            } else {
                assert(b.contains(x));
                assert(b.map(f).contains(y));
            }
        }
        if a.map(f).union(b.map(f)).contains(y) {
            if a.map(f).contains(y) {
                let x = choose|x: S| a.contains(x) && y == f(x);
                assert(a.union(b).contains(x));
                assert(a.union(b).map(f).contains(y));
            } else {
                let x = choose|x: S| b.contains(x) && y == f(x);
                assert(a.union(b).contains(x));
                assert(a.union(b).map(f).contains(y));
            }
        }
    }
    assert(a.union(b).map(f) =~= a.map(f).union(b.map(f)));
}

}
