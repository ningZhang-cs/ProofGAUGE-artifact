#![allow(unused_imports)]
use vstd::prelude::*;
use vstd::seq::*;
use vstd::seq_lib::*;

fn main() {}

verus! {

pub struct SuffixParts<A> {
    pub chunk: Seq<A>,
    pub tail: Seq<A>,
}

pub proof fn seq_unequal_preserved_by_add<A>(s1: Seq<A>, s2: Seq<A>, suffix: SuffixParts<A>)
    requires s1 != s2
    ensures s1 + suffix.chunk != s2 + suffix.chunk,
            (s1 + suffix.chunk) + suffix.tail != (s2 + suffix.chunk) + suffix.tail
{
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
