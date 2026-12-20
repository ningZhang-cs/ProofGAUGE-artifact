use vstd::prelude::*;
fn main() {}
verus! {
pub open spec fn pow2(i: int) -> nat decreases i { if i <= 0 { 1 } else { pow2(i - 1) * 2 } }
fn log2(i: u64) -> (e: u64)
    requires i >= 1,
    ensures pow2(e as int) <= i < pow2((e as int)+1), e < i,
    decreases i
{
    if i == 1 { 0 } else {
        let e = log2(i / 2);
        proof {
            assert(i as int <= 2 * (i / 2) as int + 1) by (nonlinear_arith);
            assert(pow2((e as int)+1) == 2 * pow2(e as int));
            assert(pow2((e as int)+2) == 2 * pow2((e as int)+1));
        }
        e + 1
    }
}
}
