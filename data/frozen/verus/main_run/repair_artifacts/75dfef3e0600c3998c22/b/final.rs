use vstd::prelude::*;

fn main() {}

verus!{


pub proof fn seq_equal_preserved_by_add<A>(s1: Seq<A>, s2: Seq<A>, prefix: Seq<A>, suffix: Seq<A>)
    ensures s1 == s2 <==> prefix + s1 + suffix == prefix + s2 + suffix
{
    if prefix + s1 + suffix == prefix + s2 + suffix {
        assert((prefix + s1 + suffix).len() == prefix.len() + s1.len() + suffix.len());
        assert((prefix + s2 + suffix).len() == prefix.len() + s2.len() + suffix.len());
        assert(s1.len() == s2.len());
        assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            let j = prefix.len() + i;
            assert((prefix + s1 + suffix)[j] == (prefix + s1)[j]);
            assert((prefix + s2 + suffix)[j] == (prefix + s2)[j]);
            assert((prefix + s1)[j] == s1[i]);
            assert((prefix + s2)[j] == s2[i]);
        }
        assert(s1 =~= s2);
    }
    if s1 + suffix == s2 + suffix {
        assert((s1 + suffix).len() == s1.len() + suffix.len());
        assert((s2 + suffix).len() == s2.len() + suffix.len());
        assert(s1.len() == s2.len());
        assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            assert((s1 + suffix)[i] == s1[i]);
            assert((s2 + suffix)[i] == s2[i]);
        }
        assert(s1 =~= s2);
    }
}

}
