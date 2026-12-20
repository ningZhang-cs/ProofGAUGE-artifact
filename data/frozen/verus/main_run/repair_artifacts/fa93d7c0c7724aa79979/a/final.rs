use vstd::prelude::*;


fn main() {}

verus! {

fn mul_ordering(x: u32, y: u32) -> (z: u64)
    requires
        0 < x && 1 < y,
    ensures
        z as nat == (x as nat) * (y as nat),
        (x as nat) < z as nat,
{
    assert((x as nat) < (x as nat) * (y as nat)) by (nonlinear_arith)
        requires
            0 < x,
            1 < y,
    {}
    assert((x as int) * (y as int) <= u64::MAX) by (nonlinear_arith)
        requires
            0 <= x as int <= u32::MAX,
            0 <= y as int <= u32::MAX,
    {}
    (x as u64) * (y as u64)
}

}
