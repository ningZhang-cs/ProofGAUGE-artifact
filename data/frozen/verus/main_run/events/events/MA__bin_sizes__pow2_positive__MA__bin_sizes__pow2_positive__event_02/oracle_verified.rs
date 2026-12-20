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

// Return powers of two for small exponents, saturating at eight.
pub fn pow2_saturating(e: u8) -> (result: u8)
    ensures
        e <= 3 ==> result as int == pow2(e as int),
        e > 3 ==> result == 8,
        result as int <= pow2(e as int),
{
    proof {
        reveal_with_fuel(pow2, 4);
        pow2_positive(e as int);
    }
    if e == 0 { 1 } else if e == 1 { 2 } else if e == 2 { 4 } else { 8 }
}

proof fn pow2_positive(e:int)
    ensures pow2(e) > 0,
        e >= 3 ==> pow2(e) >= 8,
    decreases if e > 0 { e } else { 0 },
{
    reveal_with_fuel(pow2, 4);
    if e > 0 {
        pow2_positive(e - 1);
    }
}

}