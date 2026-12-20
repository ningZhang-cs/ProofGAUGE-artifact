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

proof fn pow2_adds(e1:int, e2:int)
    ensures
        pow2(e1) * pow2(e2) == pow2((if e1 <= 0 { 0 } else { e1 }) + (if e2 <= 0 { 0 } else { e2 })),
    decreases if e1 <= 0 { 0 } else { e1 }
{
    if e2 <= 0 {
        assert(pow2(e2) == 1);
    } else if e1 <= 0 {
        assert(pow2(e1) == 1);
    } else {
        pow2_adds(e1 - 1, e2);
        assert(pow2(e1) == pow2(e1 - 1) * 2);
        assert(pow2(e1 + e2) == pow2((e1 - 1) + e2) * 2);
        assert(pow2(e1 - 1) * pow2(e2) == pow2((e1 - 1) + e2));
        assert((pow2(e1 - 1) * 2) * pow2(e2)
            == (pow2(e1 - 1) * pow2(e2)) * 2) by (nonlinear_arith);
    }
}

}
