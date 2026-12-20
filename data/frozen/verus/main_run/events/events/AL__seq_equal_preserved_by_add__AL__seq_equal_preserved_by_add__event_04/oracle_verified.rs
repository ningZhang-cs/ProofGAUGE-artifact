use vstd::prelude::*;

fn main() {}

verus!{


pub open spec fn flatten_suffix<A>(parts: Seq<Seq<A>>) -> Seq<A>
    decreases parts.len()
{
    if parts.len() == 0 { Seq::empty() } else { parts.first() + flatten_suffix(parts.drop_first()) }
}

pub proof fn seq_equal_preserved_by_add<A>(s1: Seq<A>, s2: Seq<A>, suffix_parts: Seq<Seq<A>>)
    ensures s1 == s2 <==> s1 + flatten_suffix(suffix_parts) == s2 + flatten_suffix(suffix_parts)
{
    let suffix = flatten_suffix(suffix_parts);
    if s1 + suffix == s2 + suffix {
        assert((s1 + suffix).len() == (s2 + suffix).len());
        assert((s1 + suffix).len() == s1.len() + suffix.len());
        assert((s2 + suffix).len() == s2.len() + suffix.len());
        assert(s1 =~= s2) by {
            assert(s1.len() == s2.len());
            assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
                assert((s1 + suffix)[i] == s1[i]);
                assert((s2 + suffix)[i] == s2[i]);
            }
        }
    }
}

}
