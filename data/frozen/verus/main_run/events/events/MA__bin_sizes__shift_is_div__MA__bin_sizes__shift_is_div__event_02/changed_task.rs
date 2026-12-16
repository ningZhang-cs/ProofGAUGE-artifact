use vstd::prelude::*;


fn main() {}

verus! {

pub open spec fn pow2(i: int) -> nat
    decreases i
{
    if i <= 0 {
        1
    } else {
        pow2(i - 1) * 2
    }
}

fn shift_is_div(x:u64, shift:u64) -> (result: u64)
    requires 0 <= shift < 64,
    ensures result == x as nat / pow2(shift as int),
{
    x >> shift
}

}