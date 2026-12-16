use vstd::prelude::*;

fn main() {}

verus!{

pub fn append_marker(mut prefix: Vec<u64>, marker: u64) -> (out: Vec<u64>)
    requires prefix.len() < usize::MAX
    ensures out@ == prefix@ + seq![marker]
{
    prefix.push(marker);
    prefix
}

pub proof fn seq_equal_preserved_by_add_prefix<A>(prefix: Seq<A>, marker: A, s1: Seq<A>, s2: Seq<A>)
    ensures s1 == s2 <==> (prefix + seq![marker]) + s1 == (prefix + seq![marker]) + s2
{
    let decorated = prefix + seq![marker];
    if decorated + s1 == decorated + s2 {
        assert((decorated + s1).len() == decorated.len() + s1.len());
        assert((decorated + s2).len() == decorated.len() + s2.len());
        assert(s1.len() == s2.len());
        assert forall|i: int| 0 <= i < s1.len() implies s1[i] == s2[i] by {
            assert((decorated + s1)[decorated.len() as int + i] == s1[i]);
            assert((decorated + s2)[decorated.len() as int + i] == s2[i]);
        }
        assert(s1 =~= s2);
    }
}
}
