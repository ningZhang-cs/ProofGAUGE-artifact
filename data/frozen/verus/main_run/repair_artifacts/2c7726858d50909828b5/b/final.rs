use vstd::prelude::*;
fn main() {}
verus! {

pub open spec fn set_fold<A, B>(s: Set<A>, zero: B, f: spec_fn(B, A) -> B) -> B
    recommends
        s.finite(),
    decreases s.len(),
{
    if s.finite() {
        if s.len() == 0 {
            zero
        } else {
            let a = s.choose();
            f(set_fold(s.remove(a), zero, f), a)
        }
    } else {
        zero
    }
}

spec fn map_fold<A, B>(s: Set<A>, f: spec_fn(A) -> B) -> (Set<B>, nat)
    recommends
        s.finite(),
{
    set_fold(s, (Set::<B>::empty(), 0nat),
        |state: (Set<B>, nat), a: A| (state.0.insert(f(a)), state.1 + 1))
}

proof fn map_fold_finite<A, B>(s: Set<A>, f: spec_fn(A) -> B)
    requires
        s.finite(),
    ensures
        map_fold(s, f).0.finite(),
        map_fold(s, f).1 == s.len(),
{
    map_fold_finite_induction(s, f);
}

proof fn map_fold_finite_induction<A, B>(s: Set<A>, f: spec_fn(A) -> B)
    requires s.finite(),
    ensures
        map_fold(s, f).0.finite(),
        map_fold(s, f).1 == s.len(),
    decreases s.len(),
{
    if s.len() != 0 {
        let a = s.choose();
        map_fold_finite_induction(s.remove(a), f);
        assert(map_fold(s, f) == (
            map_fold(s.remove(a), f).0.insert(f(a)),
            map_fold(s.remove(a), f).1 + 1,
        ));
    } else {
        assert(map_fold(s, f) == (Set::<B>::empty(), 0nat));
    }
}

} // verus!
