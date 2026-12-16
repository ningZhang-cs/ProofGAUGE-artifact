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

proof fn log2_nat(i: nat) -> (e: nat)
    requires i >= 1,
    ensures pow2(e as int) <= i < pow2((e + 1) as int),
    decreases i,
{
    if i == 1 {
        0
    } else {
        let half = (i / 2) as nat;
        assert(half >= 1 && half < i);
        let e = log2_nat(half);
        assert(pow2((e + 1) as int) == pow2(e as int) * 2);
        assert(pow2((e + 2) as int) == pow2((e + 1) as int) * 2);
        assert(i == 2 * half + i % 2);
        (e + 1) as nat
    }
}

fn log2(i: u64) -> (e: u64)
    requires i >= 1,
    ensures pow2(e as int) <= i < pow2((e as int) + 1), e < i,
    decreases i
{
    if i == 1 {
        0
    } else {
        let half = i / 2;
        assert(half >= 1 && half < i);
        let e = log2(half);
        assert(pow2((e as int) + 1) == pow2(e as int) * 2);
        assert(pow2((e as int) + 2) == pow2((e as int) + 1) * 2);
        assert(i == 2 * (half as int) + i % 2);
        e + 1
    }
}

}
