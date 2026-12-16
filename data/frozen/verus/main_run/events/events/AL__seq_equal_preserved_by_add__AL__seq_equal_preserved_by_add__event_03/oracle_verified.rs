use vstd::prelude::*;

fn main() {}

verus!{


pub proof fn seq_equal_preserved_by_add<A>(s1: Seq<A>, s2: Seq<A>, suffix1: Seq<A>, suffix2: Seq<A>)
    requires s1.len() == s2.len()
    ensures s1 + suffix1 == s2 + suffix2 <==> s1 == s2 && suffix1 == suffix2
{
    if s1 + suffix1 == s2 + suffix2 {
        assert((s1 + suffix1).len() == (s2 + suffix2).len());
        assert((s1 + suffix1).len() == s1.len() + suffix1.len());
        assert((s2 + suffix2).len() == s2.len() + suffix2.len());
        assert(s1 =~= s2) by {
            assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
                assert((s1 + suffix1)[i] == s1[i]);
                assert((s2 + suffix2)[i] == s2[i]);
            }
        }
        assert(suffix1 =~= suffix2) by {
            assert(suffix1.len() == suffix2.len());
            assert forall|i: int| 0 <= i < suffix1.len() implies suffix1[i] == suffix2[i] by {
                assert((s1 + suffix1)[s1.len() as int + i] == suffix1[i]);
                assert((s2 + suffix2)[s2.len() as int + i] == suffix2[i]);
            }
        }
    }
}

}
