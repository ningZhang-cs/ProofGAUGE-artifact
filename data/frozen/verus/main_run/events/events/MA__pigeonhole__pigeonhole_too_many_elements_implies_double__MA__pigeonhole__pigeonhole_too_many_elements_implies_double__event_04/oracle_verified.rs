use vstd::prelude::*;


fn main() {}

verus! {

	#[verifier::external_body]
pub proof fn pigeonhole_missing_idx_implies_double(
    m: Map<nat, nat>,
    missing: nat,
    len: nat,
) -> (r: (nat, nat))
    requires
        forall |i: nat| (0 <= i < len <==> m.dom().contains(i)),
        forall |i: nat| (#[trigger] m.dom().contains(i) ==> (
            0 <= m[i] < len && m[i] != missing
        )),
        0 <= missing < len,
    ensures ({ let (i, j) = r;
        i != j
          && m.dom().contains(i)
          && m.dom().contains(j)
          && m[i] == m[j]
}),
	{
		unimplemented!()
	}

pub proof fn pigeonhole_too_many_elements_implies_double(
    values: Seq<nat>,
    len: nat,
) -> (r: (nat, nat))
    requires
        values.len() == len + 1,
        forall |i: int| 0 <= i < values.len() ==> #[trigger] values[i] < len,
    ensures ({ let (i, j) = r;
        i != j && i < values.len() && j < values.len()
          && values[i as int] == values[j as int]
    })
{
    let m = Map::new(|i: nat| i < values.len(), |i: nat| values[i as int]);
    assert forall |i: nat| 0 <= i < len + 1 <==> m.dom().contains(i) by {};
    assert forall |i: nat| #[trigger] m.dom().contains(i) implies 0 <= m[i] < len by {
        assert(m[i] == values[i as int]);
    }
    let (i, j) = pigeonhole_map_collision(m, len);
    assert(m[i] == values[i as int] && m[j] == values[j as int]);
    (i, j)
}

proof fn pigeonhole_map_collision(
    m: Map<nat, nat>,
    len: nat,
) -> (r: (nat, nat))
    requires
        forall |i: nat| (0 <= i < len + 1 <==> m.dom().contains(i)),
        forall |i: nat| #[trigger] m.dom().contains(i) ==> 0 <= m[i] < len,
    ensures ({ let (i, j) = r;
        i != j
          && m.dom().contains(i)
          && m.dom().contains(j)
          && m[i] == m[j]
    })
{
    let last = len;
    assert(m.dom().contains(last));
    let missing = m[last];
    if exists |i: nat| i < len && m[i] == missing {
        let i = choose |i: nat| i < len && m[i] == missing;
        (i, last)
    } else {
        let reduced = m.remove(last);
        assert forall |i: nat| 0 <= i < len <==> reduced.dom().contains(i) by {
            assert(reduced.dom().contains(i) <==> m.dom().contains(i) && i != last);
        }
        assert forall |i: nat| #[trigger] reduced.dom().contains(i) implies
            0 <= reduced[i] < len && reduced[i] != missing by {
            assert(reduced[i] == m[i]);
        }
        let (i, j) = pigeonhole_missing_idx_implies_double(reduced, missing, len);
        assert(m[i] == reduced[i] && m[j] == reduced[j]);
        (i, j)
    }
}


}
