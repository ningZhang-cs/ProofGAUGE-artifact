use vstd::prelude::*;
fn main() {
    let _value = increment_from_singleton(41);
}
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
    recommends
        s.finite(),
{
    set_fold(s, Set::empty(), |s1: Set<B>, a: A| s1.insert(f(a)))
}

proof fn map_fold_finite<A, B>(s: Set<A>, f: spec_fn(A) -> B)
    requires
        s.finite(),
    ensures
        map_fold(s, f).finite(),
        s.len() == 1 ==> map_fold(s, f).contains(f(s.choose())),
{
    map_fold_finite_induction(s, f);
}

proof fn map_fold_finite_induction<A, B>(s: Set<A>, f: spec_fn(A) -> B)
    requires s.finite(),
    ensures map_fold(s, f).finite(),
    decreases s.len(),
{
    if s.len() != 0 {
        let a = s.choose();
        map_fold_finite_induction(s.remove(a), f);
        assert(map_fold(s, f) == map_fold(s.remove(a), f).insert(f(a)));
    } else {
        assert(map_fold(s, f) == Set::<B>::empty());
    }
}

// Increment a value and connect the result to the singleton mapped image.
fn increment_from_singleton(x: u64) -> (result: u64)
    requires x < u64::MAX,
    ensures result == x + 1,
        map_fold(Set::<u64>::empty().insert(x),
        |a: u64| if a < u64::MAX { (a + 1) as u64 } else { a }).contains(result),
{
    proof {
        let s = Set::<u64>::empty().insert(x);
        map_fold_finite(s, |a: u64| if a < u64::MAX { (a + 1) as u64 } else { a });
        assert(s.choose() == x);
    }
    x + 1
}

} // verus!
