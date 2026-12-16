use vstd::prelude::*;

fn main() {}

verus!{


pub proof fn seq_equal_preserved_by_add<A>(s1: Seq<A>, s2: Seq<A>, suffix1: Seq<A>, suffix2: Seq<A>)
    requires s1.len() == s2.len()
    ensures s1 + suffix1 == s2 + suffix2 <==> s1 == s2 && suffix1 == suffix2
{
}

}
