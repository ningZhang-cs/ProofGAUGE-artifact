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
    if exists |i: nat| i < len && values[i as int] == values[len as int] {
        let i = choose |i: nat| i < len && values[i as int] == values[len as int];
        (i, len)
    } else {
        let sub = Map::new(|i: nat| i < len, |i: nat| values[i as int]);
        assert forall |i: nat| 0 <= i < len <==> sub.dom().contains(i) by {
        }
        assert forall |i: nat| #[trigger] sub.dom().contains(i) implies
            0 <= sub[i] < len && sub[i] != values[len as int] by {
            assert(i < len);
            assert(sub[i] == values[i as int]);
        }
        let (i, j) = pigeonhole_missing_idx_implies_double(sub, values[len as int], len);
        (i, j)
    }
}

}
