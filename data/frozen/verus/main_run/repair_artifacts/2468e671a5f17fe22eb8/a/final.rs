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

proof fn pow2_at_least_64(e: nat)
    requires e >= 64,
    ensures pow2(e as int) >= pow2(64),
    decreases e,
{
    if e > 64 {
        pow2_at_least_64((e - 1) as nat);
        assert(pow2(e as int) == pow2((e - 1) as int) * 2);
    }
}

proof fn log2(i:u64) -> (e:nat)
    requires i >= 1,
    ensures pow2(e as int) <= i < pow2((e+1) as int), e <= 63,
{
    let e = log2_nat(i as nat);
    if e >= 64 {
        pow2_at_least_64(e);
        assert(pow2(64) == 18446744073709551616) by (compute);
    }
    e
}

}
