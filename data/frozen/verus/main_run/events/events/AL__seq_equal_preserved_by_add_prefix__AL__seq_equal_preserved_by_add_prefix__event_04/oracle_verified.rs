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
    if pointwise_equal(prefix + s1, prefix + s2) {
        assert((prefix + s1) =~= (prefix + s2));
        if prefix + s1 == prefix + s2 {
        assert((prefix + s1).len() == prefix.len() + s1.len());
        assert((prefix + s2).len() == prefix.len() + s2.len());
        assert(s1.len() == s2.len());
        assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            assert((prefix + s1)[prefix.len() + i] == s1[i]);
            assert((prefix + s2)[prefix.len() + i] == s2[i]);
        }
        assert(s1 =~= s2);
        }
    }
    if s1 == s2 {
        assert(prefix + s1 == prefix + s2);
    }
}
}
