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
    let chunk = suffix.chunk;
    let tail = suffix.tail;
    prove_append_unequal(s1, s2, chunk);
    prove_append_unequal(s1 + chunk, s2 + chunk, tail);
}

proof fn prove_append_unequal<A>(s1: Seq<A>, s2: Seq<A>, suffix: Seq<A>)
    requires s1 != s2
    ensures s1 + suffix != s2 + suffix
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
}

}
