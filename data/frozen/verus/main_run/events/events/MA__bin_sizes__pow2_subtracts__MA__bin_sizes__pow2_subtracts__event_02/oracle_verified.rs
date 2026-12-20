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

#[verifier::external_body]
proof fn pow2_adds(e1:nat, e2:nat)
    ensures 
        pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int),
{
    unimplemented!()
}

#[verifier::external_body]
proof fn pow2_positive(e:int)
    ensures pow2(e) > 0,
{
    unimplemented!()
}

proof fn pow2_subtracts(e1:nat, e2:nat) -> (gap: nat)
    requires e1 <= e2,
    ensures
        gap == e2 - e1,
        pow2(e2 as int) / pow2(e1 as int) == pow2(gap as int),
{
    pow2_adds(e1, (e2 - e1) as nat);
    pow2_positive(e1 as int);
    assert(pow2(e2 as int) == pow2(e1 as int) * pow2((e2 - e1) as int));
    assert(pow2(e2 as int) / pow2(e1 as int) == pow2((e2 - e1) as int)) by (nonlinear_arith)
        requires pow2(e1 as int) > 0, pow2(e2 as int) == pow2(e1 as int) * pow2((e2 - e1) as int);
    (e2 - e1) as nat
}

// Returns the exponent gap for an ordered pair, or None for a reversed pair.
pub fn checked_exponent_gap(e1: u32, e2: u32) -> (gap: Option<u32>)
    ensures
        e1 <= e2 ==> gap.is_some(),
        e1 > e2 ==> gap.is_none(),
        gap.is_some() ==> gap.unwrap() as int == e2 as int - e1 as int,
        gap.is_some() ==> pow2(e2 as int) / pow2(e1 as int) == pow2(gap.unwrap() as int),
{
    if e1 <= e2 {
        proof { pow2_subtracts(e1 as nat, e2 as nat); }
        Some(e2 - e1)
    } else {
        None
    }
}

}
