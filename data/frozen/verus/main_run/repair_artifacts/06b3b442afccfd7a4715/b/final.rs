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
{
    pow2_adds_induction(e1, e2);
    pow2_positive(e2);
    assert(pow2(e1 as int) * pow2(e2 as int) >= pow2(e1 as int)) by (nonlinear_arith)
        requires pow2(e2 as int) >= 1;
}

proof fn pow2_positive(e: nat)
    ensures pow2(e as int) >= 1,
    decreases e,
{
    if e > 0 {
        pow2_positive((e - 1) as nat);
    }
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
