use vstd::prelude::*;

fn main() {}

verus!{

proof fn bound_set(s: Set<nat>) -> (r: nat)
    requires s.finite(),
    ensures forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
    decreases s.len(),
{
    if s == Set::<nat>::empty() {
        0
    } else {
        assert(exists|x: nat| s.contains(x)) by {
            if !(exists|x: nat| s.contains(x)) {
                assert(s =~= Set::<nat>::empty());
            }
        }
        let a = s.choose();
        assert(s.contains(a));
        vstd::set::axiom_set_remove_finite(s, a);
        vstd::set::axiom_set_remove_len(s, a);
        let b = bound_set(s.remove(a));
        if a > b { a } else { b }
    }
}

proof fn max_of_set(s: Set<nat>) -> (r: Option<nat>)
    requires
        s.finite(),
    ensures
        r.is_none() <==> s.len() == 0,
        r.is_some() ==> s.contains(r.unwrap()),
        r.is_some() ==> (forall|x: nat| #[trigger] s.contains(x) ==> x <= r.unwrap()),
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else {
        assert(exists|x: nat| s.contains(x)) by {
            if !(exists|x: nat| s.contains(x)) {
                assert(s =~= Set::<nat>::empty());
            }
        }
        let a = s.choose();
        assert(s.contains(a));
        vstd::set::axiom_set_remove_finite(s, a);
        vstd::set::axiom_set_remove_len(s, a);
        let b = max_of_set(s.remove(a));
        match b {
            None => Some(a),
            Some(v) => if a > v { Some(a) } else { Some(v) },
        }
    }
}

}
