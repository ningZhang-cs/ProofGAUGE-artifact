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
    pigeonhole_scan(m, missing, len, prev_vals, k)
}

proof fn pigeonhole_scan(m: Map<nat, nat>, missing: nat, len: nat, vals: Set<nat>, i: nat) -> (dup2: nat)
    requires
        len >= 2,
        forall |j: nat| (j < len <==> m.dom().contains(j)),
        forall |j: nat| #[trigger] m.dom().contains(j) ==> (m[j] < len && m[j] != missing),
        missing < len,
        i <= len,
        vals.finite(),
        vals.len() == i,
        forall |elt| #[trigger] vals.contains(elt) ==> exists |j: nat| j < i && m[j] == elt,
    ensures
        m.dom().contains(dup2),
        exists |dup1: nat| dup1 != dup2 && m.dom().contains(dup1) && dup1 < len && m[dup1] == m[dup2],
    decreases len - i,
{
    if i < len {
        if vals.contains(m[i]) {
            let j = choose |j: nat| j < i && m[j] == m[i];
            assert(m.dom().contains(j));
            assert(exists |dup1: nat| dup1 != i && m.dom().contains(dup1) && dup1 < len && m[dup1] == m[i]) by {
                assert(j != i);
            }
            i
        } else {
            let next = vals.insert(m[i]);
            assert forall |elt: nat| next.contains(elt) implies exists |j: nat| j < i + 1 && m[j] == elt by {
                if elt == m[i] {
                    assert(exists |j: nat| j < i + 1 && m[j] == elt) by { assert(m[i] == elt); }
                } else {
                    let j = choose |j: nat| j < i && m[j] == elt;
                    assert(j < i + 1);
                }
            }
            pigeonhole_scan(m, missing, len, next, (i + 1) as nat)
        }
    } else {
        let all = Set::new(|x: nat| x < len);
        nat_set_size(all, len);
        assert(forall |elt: nat| vals.contains(elt) ==> all.contains(elt)) by {
            assert forall |elt: nat| vals.contains(elt) implies all.contains(elt) by {
                let j = choose |j: nat| j < i && m[j] == elt;
                assert(m.dom().contains(j));
            }
        }
        assert(!vals.contains(missing)) by {
            if vals.contains(missing) {
                let j = choose |j: nat| j < i && m[j] == missing;
                assert(m.dom().contains(j));
            }
        }
        set_mismatch(all, vals, missing);
        0
    }
}

}
