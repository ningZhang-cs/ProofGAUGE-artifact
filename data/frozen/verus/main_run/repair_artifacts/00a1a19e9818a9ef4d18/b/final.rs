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

proof fn max_of_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
        s.len() > 0 ==> s.contains(r),
        s.len() == 0 ==> r == 0,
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
        let rest = s.remove(a);
        if rest.len() == 0 {
            a
        } else {
            let b = max_of_set(rest);
            if a > b { a } else { b }
        }
    }
}

}
