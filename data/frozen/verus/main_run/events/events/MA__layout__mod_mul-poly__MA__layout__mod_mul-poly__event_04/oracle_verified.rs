use vstd::prelude::*;


fn main() {}

verus! {

pub open spec fn is_multiple_of(value: int, divisor: int) -> bool {
    exists|k: int| value == #[trigger] (k * divisor)
}

pub proof fn mod_mul(a: int, b: int, c: int)
    requires is_multiple_of(b, c), c != 0
    ensures is_multiple_of(a * b, c),
{
    let k = choose|k: int| b == #[trigger] (k * c);
    assert(a * b == (a * k) * c) by (nonlinear_arith)
        requires b == k * c;
    assert(is_multiple_of(a * b, c)) by {
        assert(a * b == (a * k) * c);
    }
}
}
