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

spec fn map_fold<A, B>(s: Set<A>, f: spec_fn(A) -> B) -> Set<B>
{
    set_fold(s, Set::empty(), |s1: Set<B>, a: A| s1.insert(f(a)))
}

proof fn map_fold_finite<A, B>(s: Set<A>, f: spec_fn(A) -> B)
    ensures
        map_fold(s, f).finite(),
        !s.finite() ==> map_fold(s, f) == Set::<B>::empty(),
    decreases s.len(),
{
    if s.finite() {
        if s.len() != 0 {
            let a = s.choose();
            assert(s.contains(a));
            assert(s.remove(a).finite());
            assert(s.remove(a).len() < s.len());
            map_fold_finite(s.remove(a), f);
        }
    }
}

} // verus!
