use vstd::prelude::*;

fn main() {}

verus!{

proof fn max_of_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
        s.len() > 0 ==> s.contains(r),
        s.len() == 0 ==> r == 0,
{
    max_of_set_helper(s)
}

proof fn max_of_set_helper(s: Set<nat>) -> (r: nat)
    requires s.finite(),
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
        s.len() > 0 ==> s.contains(r),
        s.len() == 0 ==> r == 0,
    decreases s.len(),
{
    if s.len() == 0 {
        s.lemma_len0_is_empty();
        0
    } else {
        let a = s.choose();
        vstd::set::axiom_set_choose_len(s);
        vstd::set::axiom_set_remove_len(s, a);
        let m = max_of_set_helper(s.remove(a));
        if a >= m { a } else { m }
    }
}

}
