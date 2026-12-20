use vstd::prelude::*;


fn main() {}

verus! {

pub open spec fn pow2(i: int) -> nat
    decreases if i > 0 { i } else { 0 }
{
    if i <= 0 {
        1
    } else if i == 1 {
        2
    } else {
        pow2(i - 2) * 4
    }
}

proof fn pow2_positive(e:int)
    ensures pow2(e) > 0,
    decreases if e > 0 { e } else { 0 },
{
    if e > 1 {
        pow2_positive(e - 2);
    }
}

}