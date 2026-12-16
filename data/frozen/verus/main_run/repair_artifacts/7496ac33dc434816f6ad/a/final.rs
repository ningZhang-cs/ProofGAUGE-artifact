use vstd::prelude::*;

use vstd::std_specs::bits::u64_leading_zeros;
fn main() {}

verus! {

/*
Definitions from vstd
-----
vstd::std_specs::bits
-----
#[verifier::opaque]
pub open spec fn u64_leading_zeros(i: u64) -> int
    decreases i,
{
    if i == 0 {
        64
    } else {
        u64_leading_zeros(i / 2) - 1
    }
}
-----
*/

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
proof fn pow2_properties()
    ensures
        forall |e:int| pow2(e) > 0,
        forall |e:int| e > 0 ==> #[trigger] pow2(e) / 2 == pow2(e - 1),
        forall |e1, e2| 0 <= e1 < e2 ==> pow2(e1) < pow2(e2),
        forall |e1, e2| 0 <= e1 && 0 <= e2 ==> pow2(e1) * pow2(e2) == #[trigger] pow2(e1 + e2),
        forall |e1, e2| 0 <= e1 <= e2 ==> pow2(e2) / pow2(e1) == #[trigger] pow2(e2 - e1),
	{
		unimplemented!()
	}

proof fn leading_zeros_powers_of_2_helper(i: u64, exp: nat)
    requires i == pow2(exp as int), exp < 64
    ensures u64_leading_zeros(i) == 64 - exp - 1
    decreases exp
{
    pow2_properties();
    reveal(u64_leading_zeros);
    if exp == 0 {
        assert(i == 1);
        assert(u64_leading_zeros(0) == 64);
    } else {
        assert(i > 0);
        assert(i / 2 == pow2((exp - 1) as int));
        leading_zeros_powers_of_2_helper(i / 2, (exp - 1) as nat);
    }
}

proof fn leading_zeros_powers_of_2(i: u64, exp: nat)
    requires
        i == pow2(exp as int),
        exp < 64
    ensures
        u64_leading_zeros(i) == 64 - exp - 1,
        exp > 0 ==> u64_leading_zeros(i / 2) == 64 - exp,
{
    leading_zeros_powers_of_2_helper(i, exp);
    if exp > 0 {
        pow2_properties();
        assert(i / 2 == pow2((exp - 1) as int));
        leading_zeros_powers_of_2_helper(i / 2, (exp - 1) as nat);
    }
}

}
