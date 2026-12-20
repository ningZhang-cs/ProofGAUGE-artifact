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
) -> (r: (nat, nat))
    requires
        forall |i: nat| (0 <= i < len + 1 <==> m.dom().contains(i)),
        forall |i: nat| #[trigger] m.dom().contains(i) ==> 0 <= m[i] < len,
    ensures ({ let (i, j) = r;
        i < j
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
        if i < j { (i, j) } else { (j, i) }
    }
}

}
