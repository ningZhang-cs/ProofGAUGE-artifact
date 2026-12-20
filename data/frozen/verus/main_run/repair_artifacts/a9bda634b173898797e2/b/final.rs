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
    if s1 + suffix.chunk == s2 + suffix.chunk {
        assert((s1 + suffix.chunk).len() == s1.len() + suffix.chunk.len());
        assert((s2 + suffix.chunk).len() == s2.len() + suffix.chunk.len());
        assert(s1.len() == s2.len());
        assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            assert(s1[i] == (s1 + suffix.chunk)[i]);
            assert(s2[i] == (s2 + suffix.chunk)[i]);
        }
        assert(s1 =~= s2);
    }
    let a = s1 + suffix.chunk;
    let b = s2 + suffix.chunk;
    if a + suffix.tail == b + suffix.tail {
        assert((a + suffix.tail).len() == a.len() + suffix.tail.len());
        assert((b + suffix.tail).len() == b.len() + suffix.tail.len());
        assert(a.len() == b.len());
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            assert(a[i] == (a + suffix.tail)[i]);
            assert(b[i] == (b + suffix.tail)[i]);
        }
        assert(a =~= b);
    }
}

}
