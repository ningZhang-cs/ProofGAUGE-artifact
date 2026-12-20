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
}
}
