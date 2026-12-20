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

proof fn pow2_subtracts(e1:nat, e2:nat)
    ensures
        e1 <= e2 ==> pow2(e2 as int) / pow2(e1 as int) == pow2((e2 - e1) as int),
        e1 > e2 ==> pow2(e2 as int) / pow2(e1 as int) == 0,
{
    if e1 <= e2 {
        pow2_adds(e1, (e2 - e1) as nat);
        pow2_positive(e1 as int);
        assert(pow2(e2 as int) == pow2(e1 as int) * pow2((e2 - e1) as int));
        assert(pow2(e2 as int) / pow2(e1 as int) == pow2((e2 - e1) as int)) by (nonlinear_arith)
            requires pow2(e1 as int) > 0, pow2(e2 as int) == pow2(e1 as int) * pow2((e2 - e1) as int);
    } else {
        let d = (e1 - e2) as nat;
        pow2_adds(e2, d);
        pow2_positive(e2 as int);
        pow2_positive((d - 1) as int);
        assert(d > 0);
        assert(pow2(d as int) == pow2((d - 1) as int) * 2);
        assert(pow2(d as int) >= 2);
        assert(pow2(e1 as int) == pow2(e2 as int) * pow2(d as int));
        assert(pow2(e2 as int) / pow2(e1 as int) == 0) by (nonlinear_arith)
            requires pow2(e2 as int) > 0, pow2(d as int) >= 2,
                pow2(e1 as int) == pow2(e2 as int) * pow2(d as int);
    }
}

}