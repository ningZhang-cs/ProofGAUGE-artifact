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
    if s1 + suffix == s2 + suffix {
        assert((s1 + suffix).len() == s1.len() + suffix.len());
        assert((s2 + suffix).len() == s2.len() + suffix.len());
        assert(s1.len() == s2.len());
        assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            assert(s1[i] == (s1 + suffix)[i]);
            assert(s2[i] == (s2 + suffix)[i]);
        }
        assert(s1 =~= s2);
    }
    if s1.push(element) == s2.push(element) {
        assert(s1.push(element).len() == s1.len() + 1);
        assert(s2.push(element).len() == s2.len() + 1);
        assert(s1.len() == s2.len());
        assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            assert(s1[i] == s1.push(element)[i]);
            assert(s2[i] == s2.push(element)[i]);
        }
        assert(s1 =~= s2);
    }
}

pub fn append_marker_if_distinct(mut left: Vec<u64>, right: Vec<u64>, marker: u64) -> (out: Vec<u64>)
    requires left@ != right@
    ensures out@ == left@.push(marker), out@ != right@.push(marker)
{
    proof {
        seq_unequal_preserved_by_add(left@, right@, Seq::empty(), marker);
    }
    left.push(marker);
    left
}

}
