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
}

}
