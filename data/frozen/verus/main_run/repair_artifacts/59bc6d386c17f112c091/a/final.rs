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

proof fn pigeonhole_duplicate_proof(
    m: Map<nat, nat>,
    missing: nat,
    len: nat,
    prev_vals: Set<nat>,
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
        prev_vals.finite(),
        prev_vals.len() == k,
        //forall |j| 0 <= j < k ==> #[trigger] prev_vals.contains(m[j]),
        forall |elt| #[trigger] prev_vals.contains(elt) ==> exists |j| 0 <= j < k && m[j] == elt,
    ensures 
        m.dom().contains(dup2),
        exists |dup1| #![auto] dup1 != dup2 && m.dom().contains(dup1) && 0 <= dup1 < len && m[dup1] == m[dup2],
    decreases len - k,
{
    if prev_vals.contains(m[k]) {
        let j = choose |j: nat| 0 <= j < k && m[j] == m[k];
        assert(m.dom().contains(j));
        assert(m.dom().contains(k));
        k
    } else {
        let next = prev_vals.insert(m[k]);
        assert(next.finite());
        assert(next.len() == k + 1);
        assert forall |elt: nat| #[trigger] next.contains(elt) implies
            exists |j: nat| 0 <= j < k + 1 && m[j] == elt by {
            if elt == m[k] {
                assert(exists |j: nat| 0 <= j < k + 1 && m[j] == elt) by {
                    assert(0 <= k < k + 1 && m[k] == elt);
                }
            } else {
                assert(prev_vals.contains(elt));
                let j = choose |j: nat| 0 <= j < k && m[j] == elt;
                assert(0 <= j < k + 1 && m[j] == elt);
            }
        }
        if k + 1 < len {
            pigeonhole_duplicate_proof(m, missing, len, next, (k + 1) as nat)
        } else {
            let all = Set::new(|i: nat| i < len);
            nat_set_size(all, len);
            assert forall |elt: nat| next.contains(elt) implies all.contains(elt) by {
                let j = choose |j: nat| 0 <= j < k + 1 && m[j] == elt;
                assert(j < len);
                assert(m.dom().contains(j));
            }
            assert(!next.contains(missing)) by {
                if next.contains(missing) {
                    let j = choose |j: nat| 0 <= j < k + 1 && m[j] == missing;
                    assert(m.dom().contains(j));
                }
            }
            set_mismatch(all, next, missing);
            proof_from_false()
        }
    }
}


pub fn pigeonhole_missing_idx_implies_double_helper(
    m: Ghost<Map<nat, nat>>,
    missing: Ghost<nat>,
    len: Ghost<nat>,
    prev_vals: Ghost<Set<nat>>,
    k: usize,
) -> (result: (usize, Ghost<nat>))
    requires
        len@ >= 2,
        forall |i: nat| (i < len@ <==> m@.dom().contains(i)),
        forall |i: nat| (#[trigger] m@.dom().contains(i) ==> (m@[i] < len@ && m@[i] != missing@)),
        missing@ < len@,
        (k as nat) < len@,
        k < usize::MAX,
        prev_vals@.finite(),
        prev_vals@.len() == k,
        forall |elt| #[trigger] prev_vals@.contains(elt) ==> exists |j: nat| j < k && m@[j] == elt,
    ensures
        result.0 == k + 1,
        m@.dom().contains(result.1@),
        exists |dup1: nat| #![auto] dup1 != result.1@ && m@.dom().contains(dup1) && dup1 < len@ && m@[dup1] == m@[result.1@],
{
    let ghost dup = pigeonhole_duplicate_proof(m@, missing@, len@, prev_vals@, k as nat);
    (k + 1, Ghost(dup))
}

}
