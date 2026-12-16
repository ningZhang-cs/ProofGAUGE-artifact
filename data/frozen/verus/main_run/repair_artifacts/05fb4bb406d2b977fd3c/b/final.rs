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

proof fn pow2_adds(e1:nat, e2:nat)
    ensures 
        pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int),
        pow2((e1 + e2) as int) >= pow2(e1 as int),
{
    pow2_adds_induction(e1, e2);
    pow2_positive(e2);
    assert(pow2(e1 as int) * pow2(e2 as int) >= pow2(e1 as int)) by (nonlinear_arith)
        requires pow2(e1 as int) >= 0, pow2(e2 as int) >= 1;
}

proof fn pow2_adds_induction(e1: nat, e2: nat)
    ensures pow2(e1 as int) * pow2(e2 as int) == pow2((e1 + e2) as int),
    decreases e1,
{
    if e1 > 0 {
        pow2_adds_induction((e1 - 1) as nat, e2);
        assert(pow2(e1 as int) == pow2((e1 - 1) as int) * 2);
        assert(pow2((e1 + e2) as int) == pow2(((e1 - 1) + e2) as int) * 2);
        assert((pow2((e1 - 1) as int) * 2) * pow2(e2 as int)
            == (pow2((e1 - 1) as int) * pow2(e2 as int)) * 2) by (nonlinear_arith);
    } else {
        assert(e1 == 0);
        assert(pow2(0) == 1);
    }
}


proof fn pow2_positive(e: nat)
    ensures pow2(e as int) >= 1,
    decreases e,
{
    if e > 0 {
        pow2_positive((e - 1) as nat);
        assert(pow2(e as int) == pow2((e - 1) as int) * 2);
    }
}

// Compute a product of powers, returning None if doubling would overflow.
fn pow2_product(e1: u32, e2: u32) -> (result: Option<u64>)
    requires e1 as nat + e2 as nat <= u32::MAX as nat,
    ensures
        result.is_some() ==> result.unwrap() as nat == pow2(e1 as int) * pow2(e2 as int),
        result.is_none() ==> pow2(e1 as int + e2 as int) > u64::MAX as nat,
{
    let total = e1 + e2;
    let mut i: u32 = 0;
    let mut value: u64 = 1;
    while i < total
        invariant
            i <= total,
            total as nat == e1 as nat + e2 as nat,
            value as nat == pow2(i as int),
        decreases total - i,
    {
        if value > u64::MAX / 2 {
            proof {
                pow2_adds((i + 1) as nat, (total - i - 1) as nat);
                assert(pow2((i + 1) as int) == pow2(i as int) * 2);
            }
            return None;
        }
        value = value * 2;
        i = i + 1;
    }
    proof { pow2_adds(e1 as nat, e2 as nat); }
    Some(value)
}

}
