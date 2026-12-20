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
{
    if e > 0 {
        pow2_positive_nonnegative(e);
    }
}

proof fn pow2_positive_nonnegative(e: int)
    requires e >= 0,
    ensures pow2(e) > 0,
    decreases e,
{
    if e > 1 {
        pow2_positive_nonnegative(e - 2);
    }
}

}
