use vstd::prelude::*;


fn main() {}

verus! {

pub proof fn mod_trans(a: int, b: int, c: int)
    requires c != 0,
        if b == 0 { a == 0 } else { a % b == 0 && b % c == 0 },
    ensures a % c == 0
{
}

}
