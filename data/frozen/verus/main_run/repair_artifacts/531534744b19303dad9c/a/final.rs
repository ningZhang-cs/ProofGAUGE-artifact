use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures s.push(e).to_set() == s.to_set().insert(e)
{ unimplemented!() }

pub proof fn map_values_to_set_eq_to_set_mk_map_values<A, B>(s: Seq<A>, map: spec_fn(A) -> B)
    ensures
        s.map_values(map).to_set() == s.to_set().mk_map(map).values(),
        forall|y: B| #[trigger] s.to_set().mk_map(map).values().contains(y) <==>
            (exists|i: int| 0 <= i < s.len() && map(s[i]) == y),
{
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
    assert forall|y: B| #[trigger] m.values().contains(y) <==>
        (exists|i: int| 0 <= i < s.len() && map(s[i]) == y) by {
        if m.values().contains(y) {
            assert(mapped.to_set().contains(y));
            let i = choose|i: int| 0 <= i < mapped.len() && mapped[i] == y;
            assert(mapped[i] == map(s[i]));
            assert(exists|i: int| 0 <= i < s.len() && map(s[i]) == y);
        }
        if exists|i: int| 0 <= i < s.len() && map(s[i]) == y {
            let i = choose|i: int| 0 <= i < s.len() && map(s[i]) == y;
            assert(mapped[i] == map(s[i]));
            assert(mapped.to_set().contains(y));
            assert(m.values().contains(y));
        }
    }
}

}
