use vstd::prelude::*;

fn main() {}

verus!{


pub proof fn seq_equal_preserved_by_add_prefix<A>(prefix: Seq<A>, s1: Seq<A>, s2: Seq<A>)
    ensures
        s1 == s2 <==> prefix + s1 == prefix + s2,
        s1 == s2 <==> s1 + prefix == s2 + prefix
{
    if prefix + s1 == prefix + s2 {
        assert((prefix + s1).len() == prefix.len() + s1.len());
        assert((prefix + s2).len() == prefix.len() + s2.len());
        assert(s1.len() == s2.len());
        assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            assert((prefix + s1)[prefix.len() as int + i] == s1[i]);
            assert((prefix + s2)[prefix.len() as int + i] == s2[i]);
        }
        assert(s1 =~= s2);
    }
    if s1 + prefix == s2 + prefix {
        assert((s1 + prefix).len() == s1.len() + prefix.len());
        assert((s2 + prefix).len() == s2.len() + prefix.len());
        assert(s1.len() == s2.len());
        assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            assert((s1 + prefix)[i] == s1[i]);
            assert((s2 + prefix)[i] == s2[i]);
        }
        assert(s1 =~= s2);
    }
}
}
