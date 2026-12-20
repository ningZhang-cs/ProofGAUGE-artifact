use vstd::prelude::*;


fn main() {}

verus! {

pub open spec fn pow2_acc(i: int, acc: nat) -> nat
    decreases i
{
    if i <= 0 {
        acc
    } else {
        pow2_acc(i - 1, acc * 2)
    }
}

pub open spec fn pow2(i: int) -> nat {
    pow2_acc(i, 1)
}

proof fn pow2_acc_scale(i: int, acc: nat)
    ensures pow2_acc(i, acc) == acc * pow2_acc(i, 1),
    decreases i,
{
    if i > 0 {
        pow2_acc_scale(i - 1, acc * 2);
        pow2_acc_scale(i - 1, 2);
        assert(pow2_acc(i, acc) == pow2_acc(i - 1, acc * 2));
        assert(pow2_acc(i, 1) == pow2_acc(i - 1, 2));
        assert((acc * 2) * pow2_acc(i - 1, 1)
            == acc * (2 * pow2_acc(i - 1, 1))) by (nonlinear_arith);
        assert(acc * pow2_acc(i - 1, 2) == acc * (2 * pow2_acc(i - 1, 1)));
        assert(pow2_acc(i, acc) == acc * pow2_acc(i, 1));
    } else {
        assert(pow2_acc(i, acc) == acc);
        assert(pow2_acc(i, 1) == 1);
    }
}

proof fn pow2_adds(e1:nat, e2:nat)
    ensures 
        pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int),
{
    pow2_adds_induction(e1, e2);
}

proof fn pow2_adds_induction(e1: nat, e2: nat)
    ensures pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int),
    decreases e1,
{
    if e1 > 0 {
        pow2_adds_induction((e1 - 1) as nat, e2);
        pow2_acc_scale((e1 - 1) as int, 2);
        pow2_acc_scale(((e1 - 1) + e2) as int, 2);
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
