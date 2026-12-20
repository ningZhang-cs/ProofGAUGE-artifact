use vstd::prelude::*;
fn main() {}
verus! {
pub open spec fn pow2(i: nat) -> nat
    decreases i
{
    if i == 0 { 1 } else { pow2((i - 1) as nat) * 2 }
}
proof fn log2(i:u64) -> (e:nat)
    requires i >= 1,
    ensures pow2(e) <= i < pow2((e+1) as nat),
    decreases i
{
    if i == 1 { 0 } else {
        let e = log2(i / 2);
        assert(i / 2 >= 1);
        assert(i as int <= 2 * (i / 2) as int + 1) by (nonlinear_arith);
        assert(pow2((e+1) as nat) == 2 * pow2(e));
        assert(pow2((e+2) as nat) == 2 * pow2((e+1) as nat));
        e + 1
    }
}
}
