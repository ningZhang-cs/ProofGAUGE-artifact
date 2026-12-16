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

proof fn max_of_set(s: Seq<nat>) -> (r: nat)
    ensures
        forall|i: int| 0 <= i < s.len() ==> s[i] <= r,
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        let prefix = s.drop_last();
        let b = max_of_set(prefix);
        let a = s[s.len() - 1];
        let r = if a > b { a } else { b };
        assert forall|i: int| 0 <= i < s.len() implies s[i] <= r by {
            if i < prefix.len() {
                assert(prefix[i] == s[i]);
            } else {
                assert(i == s.len() - 1);
            }
        }
        r
    }
}

}
