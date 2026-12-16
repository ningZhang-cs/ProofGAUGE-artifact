#![allow(unused_imports)]
use vstd::prelude::*;
use vstd::seq::*;
use vstd::seq_lib::*;

fn main() {}

verus! {

pub proof fn seq_unequal_preserved_by_add<A>(s1: Seq<A>, s2: Seq<A>, suffix: Seq<A>, suffix2: Seq<A>)
    requires s1 != s2, (s1.len() == s2.len() || suffix.len() == suffix2.len())
    ensures s1 + suffix != s2 + suffix2
{
    if s1 + suffix == s2 + suffix2 {
        assert((s1 + suffix).len() == s1.len() + suffix.len());
        assert((s2 + suffix2).len() == s2.len() + suffix2.len());
        assert(s1.len() == s2.len());
        assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            assert(s1[i] == (s1 + suffix)[i]);
            assert(s2[i] == (s2 + suffix2)[i]);
        }
        assert(s1 =~= s2);
    }
}

}
