use vstd::assert_sets_equal;
use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures s.push(e).to_set() == s.to_set().insert(e)
{ unimplemented!() }

pub open spec fn with_nonempty_default<A>(s: Seq<A>, fallback: A) -> Seq<A> {
    if s.len() == 0 { seq![fallback] } else { s }
}

pub proof fn map_values_to_set_eq_to_set_mk_map_values<A, B>(s: Seq<A>, map: spec_fn(A) -> B, fallback: A)
    ensures
        with_nonempty_default(s, fallback).map_values(map).to_set()
            == with_nonempty_default(s, fallback).to_set().mk_map(map).values(),
        with_nonempty_default(s, fallback).map_values(map).to_set().contains(
            if s.len() == 0 { map(fallback) } else { map(s[0]) }),
{
    let s = with_nonempty_default(s, fallback);
    let lhs = s.map_values(map).to_set();
    let rhs = s.to_set().mk_map(map).values();
    assert_sets_equal!(lhs == rhs, y => {
        if lhs.contains(y) {
            let i = choose|i: int| 0 <= i < s.map_values(map).len() && s.map_values(map)[i] == y;
            assert(s.to_set().contains(s[i]));
            assert(s.map_values(map)[i] == map(s[i]));
            assert(s.to_set().mk_map(map)[s[i]] == y);
            assert(s.to_set().mk_map(map).dom().contains(s[i]));
            assert(exists|x: A| s.to_set().mk_map(map).dom().contains(x) && s.to_set().mk_map(map)[x] == y);
            assert(s.to_set().mk_map(map).contains_value(y));
            assert(rhs.contains(y));
        }
        if rhs.contains(y) {
            let x = choose|x: A| s.to_set().mk_map(map).dom().contains(x) && s.to_set().mk_map(map)[x] == y;
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(s.map_values(map)[i] == map(s[i]));
            assert(s.map_values(map).contains(y));
            assert(lhs.contains(y));
        }
    });
    assert(s.len() > 0);
    assert(s.map_values(map)[0] == map(s[0]));
    assert(s.map_values(map).contains(map(s[0])));

}

}
