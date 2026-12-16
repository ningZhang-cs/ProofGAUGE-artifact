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

proof fn log2(i:u64) -> (e:nat)
    ensures if i == 0 { e == 0 } else { pow2(e as int) <= i < pow2((e+1) as int) },
{
    if i == 0 {
        0
    } else {
        search(i as nat, 0)
    }
}

}
