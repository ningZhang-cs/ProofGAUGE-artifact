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
    m: Map<nat, nat>,
    len: nat,
    count: nat,
) -> (r: (nat, nat))
    requires
        count > len,
        forall |i: nat| (0 <= i < count <==> m.dom().contains(i)),
        forall |i: nat| #[trigger] m.dom().contains(i) ==> 0 <= m[i] < len,
    ensures ({ let (i, j) = r;
        i != j
          && m.dom().contains(i)
          && m.dom().contains(j)
          && m[i] == m[j]
    })
{
    assert(m.dom().contains(len));
    if exists |i: nat| i < len && m[i] == m[len] {
        let i = choose |i: nat| i < len && m[i] == m[len];
        (i, len)
    } else {
        let sub = Map::new(|i: nat| i < len, |i: nat| m[i]);
        assert forall |i: nat| 0 <= i < len <==> sub.dom().contains(i) by {
        }
        assert forall |i: nat| #[trigger] sub.dom().contains(i) implies
            0 <= sub[i] < len && sub[i] != m[len] by {
            assert(i < len);
            assert(m.dom().contains(i));
            assert(sub[i] == m[i]);
        }
        let (i, j) = pigeonhole_missing_idx_implies_double(sub, m[len], len);
        (i, j)
    }
}

}
