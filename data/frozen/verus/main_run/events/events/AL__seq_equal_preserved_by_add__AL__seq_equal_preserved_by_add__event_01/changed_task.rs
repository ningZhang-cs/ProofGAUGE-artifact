use vstd::prelude::*;

fn main() {}

verus!{


pub proof fn seq_equal_preserved_by_add<A>(s1: Seq<A>, s2: Seq<A>, prefix: Seq<A>, suffix: Seq<A>)
    ensures s1 == s2 <==> prefix + s1 + suffix == prefix + s2 + suffix
{
}

}
