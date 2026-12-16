use vstd::prelude::*;

fn main() {}

verus!{

pub open spec fn pointwise_equal<A>(left: Seq<A>, right: Seq<A>) -> bool {
    left.len() == right.len()
    && forall|i: int| 0 <= i < left.len() ==> left[i] == right[i]
}

pub proof fn seq_equal_preserved_by_add_prefix<A>(prefix: Seq<A>, s1: Seq<A>, s2: Seq<A>)
    ensures s1 == s2 <==> pointwise_equal(prefix + s1, prefix + s2)
{
}
}
