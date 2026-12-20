use vstd::prelude::*;


fn main() {}

verus! {

pub fn mod_mul(a: u32, b: u32, c: u32) -> (product: u64)
    requires c > 0, b % c == 0
    ensures product as int == (a as int) * (b as int),
            (product as int) % (c as int) == 0,
{
    let product = (a as u64) * (b as u64);

    product
}
}
