use vstd::prelude::*;
fn main() {}
verus!{
proof fn max_of_set(s: Set<nat>) -> (r: nat)
    requires s.finite(),
    ensures (forall|x: nat| #[trigger] s.contains(x) ==> x <= r),
        s.len() > 0 ==> s.contains(r),
        s.len() == 0 ==> r == 0,
    decreases s.len(),
{
    if s.len() == 0 { 0 } else {
        let x = s.choose();
        let t = s.remove(x);
        assert(s.contains(x));
        assert(t.len() < s.len());
        let m = max_of_set(t);
        if x > m { x } else { m }
    }
}
}
