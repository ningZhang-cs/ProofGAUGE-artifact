use vstd::prelude::*;

fn main() {}

verus! {

proof fn lemma_map_distribute<S,T>(s1: Set<S>, s2: Set<S>, s3: Set<S>, f: spec_fn(S) -> T)
    ensures s1.union(s2).union(s3).map(f) == s1.map(f).union(s2.map(f)).union(s3.map(f))
{
}

}
