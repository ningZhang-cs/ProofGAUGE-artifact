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

// Represent an ordered pair of exponents by its lower exponent and the
// nonnegative distance to its upper exponent.
proof fn pow2_subtracts(base: nat, distance: nat)
    ensures
        pow2((base + distance) as int) / pow2(base as int) == pow2(distance as int),
        pow2((base + distance) as int) % pow2(base as int) == 0,
{
    pow2_adds(base, distance);
    pow2_positive(base as int);
    assert(pow2((base + distance) as int) / pow2(base as int) == pow2(distance as int)) by (nonlinear_arith)
        requires pow2((base + distance) as int) == pow2(base as int) * pow2(distance as int),
                 pow2(base as int) > 0;
    assert(pow2((base + distance) as int) % pow2(base as int) == 0) by (nonlinear_arith)
        requires pow2((base + distance) as int) == pow2(base as int) * pow2(distance as int),
                 pow2(base as int) > 0;
}

}
