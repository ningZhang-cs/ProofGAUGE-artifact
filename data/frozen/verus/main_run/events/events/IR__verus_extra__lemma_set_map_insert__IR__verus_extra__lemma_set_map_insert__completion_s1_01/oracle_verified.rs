use vstd::prelude::*;
fn main() {}
verus! {

proof fn map_insert_once<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|b: B| s.insert(x).map(f).contains(b) implies s.map(f).insert(f(x)).contains(b) by {
            let a = choose|a: A| s.insert(x).contains(a) && f(a) == b;
            if a != x {
                assert(s.contains(a));
                assert(s.map(f).contains(b));
            }
        }
        assert forall|b: B| s.map(f).insert(f(x)).contains(b) implies s.insert(x).map(f).contains(b) by {
            if b == f(x) {
                assert(s.insert(x).contains(x));
            } else {
                let a = choose|a: A| s.contains(a) && f(a) == b;
                assert(s.insert(x).contains(a));
            }
        }
    }
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
        s.insert(x).insert(y).map(f) == s.map(f).insert(f(x)).insert(f(y)),
{
    map_insert_once(s, f, x);
    map_insert_once(s.insert(x), f, y);
}

} // verus!
