use vstd::prelude::*;
fn main() {}
verus!{
proof fn max_of_set(s: Set<nat>) -> (r: Option<nat>)
    requires s.finite(),
    ensures
        r.is_none() <==> s.len() == 0,
        r.is_some() ==> s.contains(r.unwrap()),
        r.is_some() ==> (forall|x: nat| #[trigger] s.contains(x) ==> x <= r.unwrap()),
    decreases s.len(),
{
    if s.len() == 0 { None } else {
        let x = s.choose();
        let t = s.remove(x);
        assert(s.contains(x));
        assert(t.len() < s.len());
        let m = max_of_set(t);
        match m {
            None => Some(x),
            Some(y) => if x > y { Some(x) } else { Some(y) },
        }
    }
}
}
