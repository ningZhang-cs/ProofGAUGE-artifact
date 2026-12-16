use vstd::prelude::*;

fn main() {}

verus! {

pub struct BinMultiple {
    pub count: int,
    pub width: int,
}

impl BinMultiple {
    pub open spec fn total(&self) -> int {
        self.count * self.width
    }
}

pub proof fn lemma_div_by_multiple(bin: BinMultiple)
    requires
        0 <= bin.count,
        0 < bin.width,
    ensures
        bin.total() / bin.width == bin.count,
        bin.total() % bin.width == 0,
{
    assert((bin.count * bin.width) / bin.width == bin.count) by (nonlinear_arith)
        requires bin.width > 0;
    assert((bin.count * bin.width) % bin.width == 0) by (nonlinear_arith)
        requires bin.width > 0;
}

}
