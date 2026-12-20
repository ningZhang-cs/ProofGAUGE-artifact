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
    assert(x < z) by (nonlinear_arith)
        requires
            0 < x,
            1 < y,
            x * y == z,
    {}
}

}
