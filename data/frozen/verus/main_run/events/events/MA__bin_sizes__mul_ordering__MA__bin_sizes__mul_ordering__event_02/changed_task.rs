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
    (x as u64) * (y as u64)
}

}
