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
    let input = s;
    let s = with_nonempty_default(input, fallback);
    let mapped = s.map_values(map);
    let m = s.to_set().mk_map(map);
    assert forall|v: B| mapped.to_set().contains(v) implies m.values().contains(v) by {
        let i = choose|i: int| 0 <= i < mapped.len() && mapped[i] == v;
        assert(s.to_set().contains(s[i]));
        assert(m.dom().contains(s[i]));
        assert(m[s[i]] == map(s[i]));
        assert(mapped[i] == map(s[i]));
    }
    assert forall|v: B| m.values().contains(v) implies mapped.to_set().contains(v) by {
        let a = choose|a: A| m.dom().contains(a) && m[a] == v;
        assert(s.to_set().contains(a));
        let i = choose|i: int| 0 <= i < s.len() && s[i] == a;
        assert(m[a] == map(a));
        assert(mapped[i] == map(s[i]));
    }
    assert(mapped.to_set() =~= m.values());
    assert(s.len() > 0);
    assert(mapped.len() == s.len());
    assert(mapped[0] == map(s[0]));
    assert(mapped.to_set().contains(mapped[0]));
    assert(s[0] == if input.len() == 0 { fallback } else { input[0] });
}

}
