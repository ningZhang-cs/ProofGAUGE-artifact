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
    proof {
        assert(((b as int) * (d as int)) / (d as int) == b as int) by (nonlinear_arith)
            requires d > 0;
    }
    let total = b * d;
    total / d
}

}
