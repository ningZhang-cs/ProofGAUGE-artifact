use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
        s.insert(x).insert(y).map(f) == s.map(f).insert(f(x)).insert(f(y)),
{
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
