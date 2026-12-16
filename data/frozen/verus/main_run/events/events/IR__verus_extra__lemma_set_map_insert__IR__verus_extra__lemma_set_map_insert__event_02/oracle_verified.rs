use vstd::prelude::*;
fn main() {}
verus! {

proof fn map_one<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall |y: B| s.insert(x).map(f).contains(y) implies s.map(f).insert(f(x)).contains(y) by {
        let a = choose |a: A| s.insert(x).contains(a) && f(a) == y;
        if a != x { assert(s.contains(a)); assert(s.map(f).contains(y)); }
    }
    assert forall |y: B| s.map(f).insert(f(x)).contains(y) implies s.insert(x).map(f).contains(y) by {
        if y == f(x) { assert(s.insert(x).contains(x)); }
        else { let a = choose |a: A| s.contains(a) && f(a) == y; assert(s.insert(x).contains(a)); }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
        s.insert(x).insert(y).map(f) == s.map(f).insert(f(x)).insert(f(y)),
{
    map_one(s, f, x);
    map_one(s.insert(x), f, y);
}

pub fn insert_clamped(x: i64, upper: i64, Ghost(s): Ghost<Set<i64>>, Ghost(f): Ghost<spec_fn(i64) -> i64>) -> (chosen: i64)
    ensures
        chosen == if x <= upper { x } else { upper },
        s.insert(chosen).insert(upper).map(f) == s.map(f).insert(f(chosen)).insert(f(upper)),
{
    let chosen = if x <= upper { x } else { upper };
    proof { lemma_set_map_insert(s, f, chosen, upper); }
    chosen
}

} // verus!
