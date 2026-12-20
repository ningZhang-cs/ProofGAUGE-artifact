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
{
    let c1: nat = (if e1 <= 0 { 0 } else { e1 }) as nat;
    let c2: nat = (if e2 <= 0 { 0 } else { e2 }) as nat;
    assert(pow2(e1) == pow2(c1 as int));
    assert(pow2(e2) == pow2(c2 as int));
    pow2_adds_induction(c1, c2);
}

proof fn pow2_adds_induction(e1: nat, e2: nat)
    ensures pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int),
    decreases e1,
{
    if e1 > 0 {
        pow2_adds_induction((e1 - 1) as nat, e2);
        assert(pow2(e1 as int) == pow2((e1 - 1) as int) * 2);
        assert(pow2((e1 + e2) as int) == pow2(((e1 - 1) + e2) as int) * 2);
        assert((pow2((e1 - 1) as int) * 2) * pow2(e2 as int)
            == (pow2((e1 - 1) as int) * pow2(e2 as int)) * 2) by (nonlinear_arith);
    } else {
        assert(e1 == 0);
        assert(pow2(0) == 1);
    }
}

}
