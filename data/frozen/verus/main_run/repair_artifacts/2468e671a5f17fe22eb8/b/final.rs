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

proof fn search(i: nat, e: nat) -> (r: nat)
    requires pow2(e as int) <= i, pow2(e as int) >= e + 1,
    ensures pow2(r as int) <= i < pow2((r + 1) as int),
    decreases i - e
{
    if pow2((e + 1) as int) <= i {
        assert(pow2((e + 1) as int) == pow2(e as int) * 2);
        search(i, e + 1)
    } else {
        e
    }
}

proof fn pow2_at_least_64(e: nat)
    requires e >= 64,
    ensures pow2(e as int) >= 18446744073709551616,
    decreases e
{
    if e == 64 {
        assert(pow2(64) == 18446744073709551616) by (compute);
    } else {
        pow2_at_least_64((e - 1) as nat);
        assert(pow2(e as int) == pow2((e - 1) as int) * 2);
    }
}

proof fn log2(i:u64) -> (e:nat)
    requires i >= 1,
    ensures pow2(e as int) <= i < pow2((e+1) as int), e <= 63,
{
    let e = search(i as nat, 0);
    if e >= 64 {
        pow2_at_least_64(e);
    }
    e
}

}
