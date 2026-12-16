use vstd::assert_sets_equal;
use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
pub proof fn push_to_set_eq_to_set_insert<A>(s: Seq<A>, e: A)
    ensures s.push(e).to_set() == s.to_set().insert(e)
{ unimplemented!() }

pub open spec fn mapped_value_set<A, B>(s: Seq<A>, map: spec_fn(A) -> B) -> Set<B> {
    Set::new(|y: B| exists|x: A| s.to_set().contains(x) && map(x) == y)
}

pub proof fn map_values_to_set_eq_to_set_mk_map_values<A, B>(s: Seq<A>, map: spec_fn(A) -> B)
    ensures s.map_values(map).to_set() == mapped_value_set(s, map),
{
    let lhs = s.map_values(map).to_set();
    let rhs = mapped_value_set(s, map);
    assert_sets_equal!(lhs == rhs, y => {
        if lhs.contains(y) {
            let i = choose|i: int| 0 <= i < s.map_values(map).len() && s.map_values(map)[i] == y;
            assert(s.to_set().contains(s[i]));
            assert(map(s[i]) == y);
            assert(exists|x: A| s.to_set().contains(x) && map(x) == y);
        }
        if rhs.contains(y) {
            let x = choose|x: A| s.to_set().contains(x) && map(x) == y;
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(s.map_values(map)[i] == y);
            assert(s.map_values(map).contains(y));
        }
    });

}

}
