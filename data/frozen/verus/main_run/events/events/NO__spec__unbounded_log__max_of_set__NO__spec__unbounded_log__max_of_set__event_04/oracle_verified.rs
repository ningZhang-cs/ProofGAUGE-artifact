use vstd::prelude::*;
fn main() {}
verus!{
proof fn max_of_set(s: Seq<nat>) -> (r: nat)
    ensures
        forall|i: int| 0 <= i < s.len() ==> s[i] <= r,
    decreases s.len(),
{
    if s.len() == 0 { 0 } else {
        let t = s.drop_last();
        let m = max_of_set(t);
        let x = s.last();
        assert forall|i: int| 0 <= i < s.len() implies s[i] <= (if x > m { x } else { m }) by {
            if i < t.len() { assert(t[i] == s[i]); } else { assert(i == s.len() - 1); assert(s[i] == x); }
        }
        if x > m { x } else { m }
    }
}
}
