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

proof fn pow2_adds(e1:nat, e2:nat)
    ensures 
        pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int),
        pow2((e1 + e2) as int) >= pow2(e1 as int),
    decreases e2
{
    if e2 == 0 {
        assert(pow2(0) == 1);
    } else {
        pow2_adds(e1, (e2 - 1) as nat);
        assert(pow2(e2 as int) == pow2((e2 - 1) as int) * 2);
        assert(pow2((e1 + e2) as int) == pow2((e1 + (e2 - 1)) as int) * 2);
        assert((pow2(e1 as int) * pow2((e2 - 1) as int)) * 2
            == pow2(e1 as int) * (pow2((e2 - 1) as int) * 2)) by (nonlinear_arith);
    }
}

}
