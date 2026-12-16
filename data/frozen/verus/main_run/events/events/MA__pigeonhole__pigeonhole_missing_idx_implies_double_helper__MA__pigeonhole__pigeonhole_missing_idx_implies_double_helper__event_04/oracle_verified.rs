use vstd::prelude::*;


fn main() {}

verus! {

	#[verifier::external_body]
proof fn set_mismatch(s1:Set<nat>, s2:Set<nat>, missing:nat)
    requires
        s1.finite(),
        s2.finite(),
        s1.len() == s2.len(),
        forall |elt| s2.contains(elt) ==> s1.contains(elt),
        s1.contains(missing),
        !s2.contains(missing),
    ensures
        false,
    decreases s1.len(),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn nat_set_size(s:Set<nat>, bound:nat)
    requires
        forall |i: nat| (0 <= i < bound <==> s.contains(i)),
    ensures
        s.finite(),
        s.len() == bound,
	{
		unimplemented!()
	}

proof fn find_ordered_duplicate(
    m: Map<nat, nat>, missing: nat, len: nat, prev_vals: Set<nat>, k: nat,
) -> (pair: (nat, nat))
    requires
        forall |i: nat| (i < len <==> m.dom().contains(i)),
        forall |i: nat| (#[trigger] m.dom().contains(i) ==> (m[i] < len && m[i] != missing)),
        missing < len,
        k <= len,
        prev_vals.finite(),
        prev_vals.len() == k,
        forall |elt| #[trigger] prev_vals.contains(elt) ==> exists |j: nat| j < k && m[j] == elt,
    ensures
        pair.0 < pair.1 < len,
        m.dom().contains(pair.0), m.dom().contains(pair.1),
        m[pair.0] == m[pair.1],
    decreases len - k,
{
    if k == len {
        let universe = Set::new(|i: nat| i < len);
        nat_set_size(universe, len);
        assert forall |elt: nat| prev_vals.contains(elt) implies universe.contains(elt) by {
            let j = choose |j: nat| j < k && m[j] == elt;
            assert(m.dom().contains(j));
        }
        assert(!prev_vals.contains(missing)) by {
            if prev_vals.contains(missing) {
                let j = choose |j: nat| j < k && m[j] == missing;
                assert(m.dom().contains(j));
            }
        }
        set_mismatch(universe, prev_vals, missing);
        (0, 0)
    } else {
        assert(m.dom().contains(k));
        if prev_vals.contains(m[k]) {
            let j = choose |j: nat| j < k && m[j] == m[k];
            assert(m.dom().contains(j));
            (j, k)
        } else {
            let next = prev_vals.insert(m[k]);
            assert(next.len() == k + 1);
            assert forall |elt: nat| next.contains(elt) implies exists |j: nat| j < k + 1 && m[j] == elt by {
                if elt == m[k] {
                    assert(k < k + 1);
                } else {
                    assert(prev_vals.contains(elt));
                    let j = choose |j: nat| j < k && m[j] == elt;
                    assert(j < k + 1);
                }
            }
            find_ordered_duplicate(m, missing, len, next, (k + 1) as nat)
        }
    }
}

pub proof fn pigeonhole_missing_idx_implies_double_helper(
    m: Map<nat, nat>,
    missing: nat,
    len: nat,
    prev_vals: Seq<nat>,
    k: nat,
) -> (dup2: nat)
    requires
        len >= 2,
        forall |i: nat| (0 <= i < len <==> m.dom().contains(i)),
        forall |i: nat| (#[trigger] m.dom().contains(i) ==> (
            0 <= m[i] < len && m[i] != missing
        )),
        0 <= missing < len,
        0 <= k < len,
        prev_vals.no_duplicates(),
        prev_vals.len() == k,
        //forall |j| 0 <= j < k ==> #[trigger] prev_vals.contains(m[j]),
        forall |elt| #[trigger] prev_vals.to_set().contains(elt) ==> exists |j| 0 <= j < k && m[j] == elt,
    ensures 
        m.dom().contains(dup2),
        exists |dup1| #![auto] dup1 != dup2 && m.dom().contains(dup1) && 0 <= dup1 < len && m[dup1] == m[dup2],
{
    prev_vals.unique_seq_to_set();
    vstd::seq_lib::seq_to_set_is_finite(prev_vals);
    let pair = find_ordered_duplicate(m, missing, len, prev_vals.to_set(), k);
    pair.1
}

}
