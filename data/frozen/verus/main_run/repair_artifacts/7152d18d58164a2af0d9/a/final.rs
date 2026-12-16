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

proof fn pow2_positive(e:int)
    ensures pow2(e) > 0,
        e > 0 ==> pow2(e) >= 2,
        e <= 0 ==> pow2(e) == 1,
    decreases e,
{
    if e > 0 {
        pow2_positive(e - 1);
    }
}

}
