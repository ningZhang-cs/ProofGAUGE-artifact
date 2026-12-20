use vstd::prelude::*;

fn main() {}

verus! {

struct BinDimensions {
    count: nat,
    width: nat,
    total: nat,
}

spec fn valid_dimensions(d: BinDimensions) -> bool {
    d.total == d.count * d.width
}

proof fn mul_ordering(d: BinDimensions)
    requires
        0 < d.count && 1 < d.width,
        valid_dimensions(d),
    ensures
        d.count < d.total,
{
    assert(d.count < d.total) by (nonlinear_arith)
        requires
            0 < d.count,
            1 < d.width,
            d.count * d.width == d.total,
    {}
}

}
