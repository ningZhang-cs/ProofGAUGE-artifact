use vstd::prelude::*;
fn main() {}
verus! {
pub open spec fn pow2(i: int) -> nat
    decreases i
{
    if i <= 0 { 1 } else { pow2(i - 1) * 2 }
}
proof fn pow2_monotone(a: nat, b: nat)
    requires a <= b,
    ensures pow2(a as int) <= pow2(b as int),
    decreases b - a
{
    if a < b {
        pow2_monotone(a, (b - 1) as nat);
        assert(pow2((b - 1) as int) >= 1) by {
            pow2_positive((b - 1) as nat);
        }
    }
}
proof fn pow2_positive(a: nat)
    ensures pow2(a as int) >= 1,
    decreases a
{
    if a > 0 { pow2_positive((a - 1) as nat); }
}
proof fn log2(i:u64) -> (e:nat)
    requires i >= 1,
    ensures pow2(e as int) <= i < pow2((e+1) as int), e <= 63,
    decreases i
{
    if i == 1 { 0 } else {
        let e = log2(i / 2);
        assert(i / 2 >= 1);
        assert(i as int <= 2 * (i / 2) as int + 1) by (nonlinear_arith);
        assert(pow2((e+1) as int) == 2 * pow2(e as int));
        assert(pow2((e+2) as int) == 2 * pow2((e+1) as int));
        if e + 1 > 63 {
            pow2_monotone(64, (e + 1) as nat);
            assert(pow2(64) == 18446744073709551616) by (compute);
        }
        e + 1
    }
}
}
