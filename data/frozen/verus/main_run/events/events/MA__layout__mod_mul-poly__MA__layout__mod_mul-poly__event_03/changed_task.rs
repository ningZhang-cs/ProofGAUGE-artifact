use vstd::prelude::*;


fn main() {}

verus! {

pub proof fn mod_mul(a: int, b: int, c: int)
    requires c != 0, a % c == 0 || b % c == 0
    ensures (a * b) % c == 0,
{

}
}
