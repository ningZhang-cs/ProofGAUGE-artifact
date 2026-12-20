use vstd::prelude::*;

fn main() {}

verus! {

pub fn lemma_div_by_multiple(b: u64, d: u64) -> (count: u64)
    requires
        0 < d,
        (b as int) * (d as int) <= u64::MAX as int,
    ensures
        count == b,
{
    let total = b * d;
    proof {
        vstd::arithmetic::div_mod::lemma_div_by_multiple(b as int, d as int);
    }
    total / d
}

}
