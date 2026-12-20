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
    if s1.len() != s2.len() {
        assert((s1 + suffix).len() != (s2 + suffix).len());
    } else {
        assert(s1 + suffix != s2 + suffix) by {
            if s1 + suffix == s2 + suffix {
                assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
                    assert((s1 + suffix)[i] == s1[i]);
                    assert((s2 + suffix)[i] == s2[i]);
                }
                assert(s1 =~= s2);
            }
        }
    }
    assert(s1.push(element) =~= s1 + seq![element]);
    assert(s2.push(element) =~= s2 + seq![element]);
    seq_unequal_preserved_by_add_for_singleton(s1, s2, element);
}

proof fn seq_unequal_preserved_by_add_for_singleton<A>(s1: Seq<A>, s2: Seq<A>, element: A)
    requires s1 != s2
    ensures s1 + seq![element] != s2 + seq![element]
{
    let suffix = seq![element];
    if s1.len() != s2.len() {
        assert((s1 + suffix).len() != (s2 + suffix).len());
    } else {
        assert(s1 + suffix != s2 + suffix) by {
            if s1 + suffix == s2 + suffix {
                assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
                    assert((s1 + suffix)[i] == s1[i]);
                    assert((s2 + suffix)[i] == s2[i]);
                }
                assert(s1 =~= s2);
            }
        }
    }
}

pub fn append_marker_if_distinct(mut left: Vec<u64>, right: Vec<u64>, marker: u64) -> (out: Vec<u64>)
    requires left@ != right@
    ensures out@ == left@.push(marker), out@ != right@.push(marker)
{
    proof { seq_unequal_preserved_by_add(left@, right@, Seq::empty(), marker); }
    left.push(marker);
    left
}

}
