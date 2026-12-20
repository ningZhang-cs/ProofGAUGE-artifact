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

pub open spec fn push_if_present<A>(s: Seq<A>, e: Option<A>) -> Seq<A> {
    match e { Some(value) => s.push(value), None => s }
}

pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: Option<A>)
    ensures match e {
        Some(value) => push_if_present(s, e).to_set() == s.to_set().insert(value),
        None => push_if_present(s, e).to_set() == s.to_set(),
    }
{
    match e {
        Some(value) => {
            push_to_set_eq_to_set_insert_once(s, value);
        },
        None => {},
    }
}

}
