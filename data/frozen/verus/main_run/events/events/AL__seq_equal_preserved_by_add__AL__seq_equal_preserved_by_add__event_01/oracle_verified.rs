use vstd::prelude::*;

fn main() {}

verus!{


pub proof fn seq_equal_preserved_by_add<A>(s1: Seq<A>, s2: Seq<A>, prefix: Seq<A>, suffix: Seq<A>)
    ensures s1 == s2 <==> prefix + s1 + suffix == prefix + s2 + suffix
{
    if prefix + s1 + suffix == prefix + s2 + suffix {
        assert((prefix + s1 + suffix).len() == (prefix + s2 + suffix).len());
        assert((prefix + s1).len() == prefix.len() + s1.len());
        assert((prefix + s2).len() == prefix.len() + s2.len());
        assert((prefix + s1 + suffix).len() == (prefix + s1).len() + suffix.len());
        assert((prefix + s2 + suffix).len() == (prefix + s2).len() + suffix.len());
        assert(s1 =~= s2) by {
            assert(s1.len() == s2.len());
            assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
                assert((prefix + s1 + suffix)[prefix.len() as int + i] == s1[i]);
                assert((prefix + s2 + suffix)[prefix.len() as int + i] == s2[i]);
            }
        }
    }
}

}
