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

proof fn pow2_adds_nat(e1:nat, e2:nat)
    ensures
        pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int),
    decreases e2,
{
    if e2 > 0 {
        pow2_adds_nat(e1, (e2 - 1) as nat);
        assert(pow2(e2 as int) == pow2((e2 - 1) as int) * 2);
        assert(pow2((e1 + e2) as int) == pow2((e1 + e2 - 1) as int) * 2);
        assert(pow2(e1 as int) * (pow2((e2 - 1) as int) * 2) == (pow2(e1 as int) * pow2((e2 - 1) as int)) * 2) by (nonlinear_arith);
    } else {
        assert(pow2(0) == 1);
    }
}

proof fn pow2_adds(e1:int, e2:int)
    ensures
        pow2(e1) * pow2(e2) == pow2((if e1 <= 0 { 0 } else { e1 }) + (if e2 <= 0 { 0 } else { e2 })),
{
    let n1: nat = if e1 <= 0 { 0 } else { e1 as nat };
    let n2: nat = if e2 <= 0 { 0 } else { e2 as nat };
    pow2_adds_nat(n1, n2);
    assert(pow2(e1) == pow2(n1 as int));
    assert(pow2(e2) == pow2(n2 as int));
}
}