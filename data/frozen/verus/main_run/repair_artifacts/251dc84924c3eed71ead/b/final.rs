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

fn log2(i: u64) -> (e: u64)
    requires i >= 1,
    ensures pow2(e as int) <= i < pow2((e as int) + 1), e < i,
    decreases i
{
    if i == 1 {
        0
    } else {
        let e = log2(i / 2);
        e + 1
    }
}

}
