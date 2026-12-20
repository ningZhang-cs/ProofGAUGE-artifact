use vstd::prelude::*;


fn main() {}

verus! {

pub open spec fn pow2(i: nat) -> nat
    decreases i
{
    if i == 0 {
        1
    } else {
        pow2((i - 1) as nat) * 2
    }
}

proof fn log2(i:u64) -> (e:nat)
    requires i >= 1,
    ensures pow2(e) <= i < pow2((e+1) as nat),
{
    proof_from_false() // TODO: replace with appropriate return value
}

}
