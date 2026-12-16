#![allow(unused_imports)]
use vstd::prelude::*;
use vstd::seq::*;
use vstd::seq_lib::*;

fn main() {}

verus! {

pub proof fn seq_unequal_preserved_by_add<A>(s1: Seq<A>, s2: Seq<A>, suffix: Seq<A>, element: A)
    requires s1 != s2
    ensures s1 + suffix != s2 + suffix,
            s1.push(element) != s2.push(element)
{
}

pub fn append_marker_if_distinct(mut left: Vec<u64>, right: Vec<u64>, marker: u64) -> (out: Vec<u64>)
    requires left@ != right@
    ensures out@ == left@.push(marker), out@ != right@.push(marker)
{
    left.push(marker);
    left
}

}
