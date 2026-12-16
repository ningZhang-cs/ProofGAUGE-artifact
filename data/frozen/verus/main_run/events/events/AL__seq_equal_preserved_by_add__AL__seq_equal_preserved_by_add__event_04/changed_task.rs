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
}

}
