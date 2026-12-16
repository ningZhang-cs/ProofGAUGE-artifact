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
}

}
