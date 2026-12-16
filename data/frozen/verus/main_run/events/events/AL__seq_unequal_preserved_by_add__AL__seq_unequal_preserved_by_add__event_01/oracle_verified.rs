#![allow(unused_imports)]
use vstd::prelude::*;
use vstd::seq::*;
use vstd::seq_lib::*;

fn main() {}

verus! {

pub proof fn seq_unequal_preserved_by_add<A>(s1: Seq<A>, s2: Seq<A>, suffix: Seq<A>)
    requires s1 != s2
    ensures s1 + suffix != s2 + suffix,
            suffix + s1 != suffix + s2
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
    if s1.len() != s2.len() {
        assert((suffix + s1).len() != (suffix + s2).len());
    } else {
        assert(suffix + s1 != suffix + s2) by {
            if suffix + s1 == suffix + s2 {
                assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
                    assert((suffix + s1)[suffix.len() + i] == s1[i]);
                    assert((suffix + s2)[suffix.len() + i] == s2[i]);
                }
                assert(s1 =~= s2);
            }
        }
    }
}

}
