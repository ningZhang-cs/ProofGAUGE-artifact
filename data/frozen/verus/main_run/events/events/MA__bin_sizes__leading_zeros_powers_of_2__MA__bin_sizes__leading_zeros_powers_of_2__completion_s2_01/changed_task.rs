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

pub open spec fn pow2(i: nat) -> nat
    decreases i
{
    if i == 0 {
        1
    } else {
        pow2((i - 1) as nat) * 2
    }
}

#[verifier::external_body]
proof fn pow2_properties()
    ensures
        forall |e:nat| pow2(e) > 0,
        forall |e:nat| e > 0 ==> #[trigger] pow2(e) / 2 == pow2((e - 1) as nat),
        forall |e1:nat, e2:nat| e1 < e2 ==> pow2(e1) < pow2(e2),
        forall |e1:nat, e2:nat| pow2(e1) * pow2(e2) == #[trigger] pow2((e1 + e2) as nat),
        forall |e1:nat, e2:nat| e1 <= e2 ==> pow2(e2) / pow2(e1) == #[trigger] pow2((e2 - e1) as nat),
	{
		unimplemented!()
	}

proof fn leading_zeros_powers_of_2(i: u64, exp: u32)
    requires
        i == pow2(exp as nat),
        exp < 64
    ensures
        u64_leading_zeros(i) == 64 - exp - 1,
{
}

}
