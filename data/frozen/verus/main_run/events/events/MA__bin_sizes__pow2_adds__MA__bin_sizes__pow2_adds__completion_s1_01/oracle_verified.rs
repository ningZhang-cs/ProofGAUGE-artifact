use vstd::prelude::*;

fn main() {}

verus! {

// Tail-recursive representation: carry the value accumulated so far.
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

proof fn acc_scale(i: int, a: nat)
    ensures pow2_acc(i, a) == a * pow2(i)
    decreases i
{
    if i > 0 {
        assert(pow2_acc(i, a) == pow2_acc(i - 1, a * 2)) by { reveal(pow2_acc); }
        assert(pow2(i) == pow2_acc(i - 1, 2)) by { reveal(pow2_acc); }
        acc_scale(i - 1, a * 2);
        acc_scale(i - 1, 2);
        assert(a * 2 * pow2(i - 1) == a * (2 * pow2(i - 1))) by (nonlinear_arith);
    } else {
        assert(pow2_acc(i, a) == a) by { reveal(pow2_acc); }
        assert(pow2(i) == 1) by { reveal(pow2_acc); }
    }
}

proof fn pow2_adds(e1:nat, e2:nat)
    ensures
        pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int),
    decreases e1
{
    if e1 > 0 {
        assert(pow2(e1 as int) == pow2_acc((e1 - 1) as int, 2)) by { reveal(pow2_acc); }
        assert(pow2((e1 + e2) as int) == pow2_acc((e1 + e2 - 1) as int, 2)) by { reveal(pow2_acc); }
        pow2_adds((e1 - 1) as nat, e2);
        acc_scale((e1 - 1) as int, 2);
        acc_scale((e1 + e2 - 1) as int, 2);
        assert(pow2(e1 as int) == 2 * pow2((e1 - 1) as int));
        assert(pow2((e1 + e2) as int) == 2 * pow2((e1 + e2 - 1) as int));
        assert(pow2((e1 - 1) as int) * pow2(e2 as int) == pow2((e1 + e2 - 1) as int));
        assert(pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int)) by (nonlinear_arith)
            requires
                pow2(e1 as int) == 2 * pow2((e1 - 1) as int),
                pow2((e1 + e2) as int) == 2 * pow2((e1 + e2 - 1) as int),
                pow2((e1 - 1) as int) * pow2(e2 as int) == pow2((e1 + e2 - 1) as int);
    } else {
        assert(pow2(0) == 1) by { reveal(pow2_acc); }
        assert(pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int)) by (nonlinear_arith)
            requires e1 == 0, pow2(0) == 1;
    }
}

}
