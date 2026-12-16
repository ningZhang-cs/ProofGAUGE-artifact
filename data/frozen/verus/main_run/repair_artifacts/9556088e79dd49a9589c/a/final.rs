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
    assert(m.dom().contains(len));
    if exists |i: nat| i < len && m[i] == m[len] {
        let i = choose |i: nat| i < len && m[i] == m[len];
        (i, len)
    } else {
        let sub = m.remove(len);
        assert forall |i: nat| 0 <= i < len <==> sub.dom().contains(i) by {
        }
        assert forall |i: nat| #[trigger] sub.dom().contains(i) implies
            0 <= sub[i] < len && sub[i] != m[len] by {
            assert(i < len);
            assert(sub[i] == m[i]);
        }
        let (i, j) = pigeonhole_missing_idx_implies_double(sub, m[len], len);
        if i < j { (i, j) } else { (j, i) }
    }
}

pub fn find_duplicate(values: &Vec<u64>, limit: usize) -> (result: (usize, usize))
    requires
        values.len() == limit + 1,
        forall |i: int| 0 <= i < values.len() ==> #[trigger] values[i] < limit,
    ensures
        result.0 < result.1 < values.len(),
        values[result.0 as int] == values[result.1 as int],
{
    proof {
        let m = Map::new(|i: nat| i < values.len(), |i: nat| values[i as int] as nat);
        assert forall |i: nat| 0 <= i < limit + 1 <==> m.dom().contains(i) by {};
        assert forall |i: nat| #[trigger] m.dom().contains(i) implies 0 <= m[i] < limit by {
            assert(m[i] == values[i as int] as nat);
        }
        let (a, b) = pigeonhole_too_many_elements_implies_double(m, limit as nat);
        assert(values[a as int] == values[b as int]);
        assert(a < b);
        assert(exists |a: int, b: int| 0 <= a < b < values.len() && values[a] == values[b]);
    }
    let mut i: usize = 0;
    while i < values.len()
        invariant
            i <= values.len(),
            exists |a: int, b: int| 0 <= a < b < values.len() && values[a] == values[b],
            forall |a: int, b: int| 0 <= a < i && a < b < values.len() ==> values[a] != values[b],
        decreases values.len() - i,
    {
        let mut j = i + 1;
        while j < values.len()
            invariant
                i < values.len(),
                i + 1 <= j <= values.len(),
                forall |a: int, b: int| 0 <= a < i && a < b < values.len() ==> values[a] != values[b],
                forall |b: int| i < b < j ==> values[i as int] != values[b],
                exists |a: int, b: int| 0 <= a < b < values.len() && values[a] == values[b],
            decreases values.len() - j,
        {
            if values[i] == values[j] { return (i, j); }
            j = j + 1;
        }
        i = i + 1;
    }
    proof {
        let (a, b) = choose |a: int, b: int| 0 <= a < b < values.len() && values[a] == values[b];
        assert(values[a] != values[b]);
    }
    (0, 0)
}

}
