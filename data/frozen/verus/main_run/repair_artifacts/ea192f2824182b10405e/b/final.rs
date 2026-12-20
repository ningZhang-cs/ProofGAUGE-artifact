use vstd::prelude::*;


fn main() {}

verus! {

pub open spec fn pow2(i: int) -> nat
    decreases if i < 0 { -i } else { i }
{
    if i == 0 {
        1
    } else if i < 0 {
        pow2(i + 1) * 2
    } else {
        pow2(i - 1) * 2
    }
}

proof fn pow2_positive(e:int)
    ensures pow2(e) > 0,
    decreases if e < 0 { -e } else { e },
{
    if e > 0 {
        pow2_positive_nonnegative(e);
    } else if e < 0 {
        pow2_positive(e + 1);
    }
}

proof fn pow2_positive_nonnegative(e: int)
    requires e >= 0,
    ensures pow2(e) > 0,
    decreases e,
{
    if e > 0 {
        pow2_positive_nonnegative(e - 1);
    }
}

}
