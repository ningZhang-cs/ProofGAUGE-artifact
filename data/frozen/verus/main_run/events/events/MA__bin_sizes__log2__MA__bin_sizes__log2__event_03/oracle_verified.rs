use vstd::prelude::*;
fn main() {}
verus! {
pub open spec fn pow2(i: int) -> nat
    decreases i
{
    if i <= 0 { 1 } else { pow2(i - 1) * 2 }
}
proof fn log2(i:u64) -> (e:nat)
    ensures if i == 0 { e == 0 } else { pow2(e as int) <= i < pow2((e+1) as int) },
    decreases i
{
    if i <= 1 { 0 } else {
        let e = log2(i / 2);
        assert(i / 2 >= 1);
        assert(i as int <= 2 * (i / 2) as int + 1) by (nonlinear_arith);
        assert(pow2((e+1) as int) == 2 * pow2(e as int));
        assert(pow2((e+2) as int) == 2 * pow2((e+1) as int));
        e + 1
    }
}
}
