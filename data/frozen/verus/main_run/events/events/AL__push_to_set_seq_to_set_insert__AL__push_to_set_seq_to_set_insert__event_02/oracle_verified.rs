use vstd::prelude::*;

fn main() {}

verus! {

pub proof fn push_to_set_eq_to_set_insert_once<A>(s: Seq<A>, e: A)
    ensures s.push(e).to_set() == s.to_set().insert(e)
{
    assert forall|x: A| s.push(e).to_set().contains(x) == s.to_set().insert(e).contains(x) by {
        if s.push(e).contains(x) {
            let i = choose|i: int| 0 <= i < s.push(e).len() && s.push(e)[i] == x;
            if i < s.len() { assert(s[i] == x); } else { assert(x == e); }
        }
        if s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(s.push(e)[i] == x);
        }
        if x == e { assert(s.push(e)[s.len() as int] == x); }
    }
    assert(s.push(e).to_set() =~= s.to_set().insert(e));
 }

pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures s.push(e).push(e).to_set() == s.to_set().insert(e)
{
    assert forall|x: A| s.push(e).to_set().contains(x) == s.to_set().insert(e).contains(x) by {
        if s.push(e).contains(x) {
            let i = choose|i: int| 0 <= i < s.push(e).len() && s.push(e)[i] == x;
            if i < s.len() { assert(s[i] == x); } else { assert(x == e); }
        }
        if s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(s.push(e)[i] == x);
        }
        if x == e { assert(s.push(e)[s.len() as int] == x); }
    }
    assert(s.push(e).to_set() =~= s.to_set().insert(e));
    push_to_set_eq_to_set_insert_once(s.push(e), e);
    assert(s.to_set().insert(e).insert(e) =~= s.to_set().insert(e));
}

pub fn push_twice(v: &mut Vec<u64>, e: u64)
    ensures
        v@ == old(v)@.push(e).push(e),
        v@.to_set() == old(v)@.to_set().insert(e),
{
    let ghost before = v@;
    v.push(e);
    v.push(e);
    proof { push_to_set_eq_to_set_insert(before, e); }
}

}
