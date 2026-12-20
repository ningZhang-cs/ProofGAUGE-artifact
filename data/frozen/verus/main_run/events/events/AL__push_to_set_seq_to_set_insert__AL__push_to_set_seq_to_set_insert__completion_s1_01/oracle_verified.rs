use vstd::prelude::*;

fn main() {}

verus!{

proof fn single_push_to_set<A>(s: Seq<A>, e: A)
    ensures s.push(e).to_set() == s.to_set().insert(e)
{
    reveal(Seq::to_set);
    reveal(Seq::contains);
    assert forall |x: A| s.push(e).contains(x) == (s.contains(x) || x == e) by {
        if s.push(e).contains(x) {
            let i = choose |i: int| 0 <= i < s.push(e).len() && s.push(e)[i] == x;
            if i < s.len() { assert(s[i] == x); }
        }
        if x == e {
            assert(s.push(e)[s.len() as int] == x);
        }
        if s.contains(x) {
            let i = choose |i: int| 0 <= i < s.len() && s[i] == x;
            assert(s.push(e)[i] == x);
        }
    }
    assert forall |x: A| s.push(e).to_set().contains(x) == s.to_set().insert(e).contains(x) by {
        assert(s.push(e).contains(x) == (s.contains(x) || x == e));
    }
    assert(s.push(e).to_set() =~= s.to_set().insert(e));
}

pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures
        s.push(e).to_set() == s.to_set().insert(e),
        forall |next: A| s.push(e).push(next).to_set() == s.to_set().insert(e).insert(next),
{
    single_push_to_set(s, e);
    assert forall |next: A| s.push(e).push(next).to_set() == s.to_set().insert(e).insert(next) by {
        single_push_to_set(s.push(e), next);
    }
}

}
