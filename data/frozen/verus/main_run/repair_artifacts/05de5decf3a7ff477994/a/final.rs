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

proof fn distinct_seq_set_len(s: Seq<nat>)
    requires s.no_duplicates(),
    ensures s.to_set().len() == s.len(),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.to_set() =~= Set::<nat>::empty());
    } else {
        let prefix = s.drop_last();
        let last = s.last();
        assert(prefix.no_duplicates());
        distinct_seq_set_len(prefix);
        assert(!prefix.contains(last));
        assert(s =~= prefix.push(last));
        assert forall |x: nat| s.to_set().contains(x) == prefix.to_set().insert(last).contains(x) by {
            if s.to_set().contains(x) {
                let i = choose |i: int| 0 <= i < s.len() && s[i] == x;
                if i < prefix.len() { assert(prefix.contains(x)); }
                else { assert(x == last); }
            } else if prefix.to_set().contains(x) {
                let i = choose |i: int| 0 <= i < prefix.len() && prefix[i] == x;
                assert(s[i] == x);
                assert(s.contains(x));
            } else if x == last {
                assert(s.contains(x));
            }
        }
        assert(s.to_set() =~= prefix.to_set().insert(last));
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
    decreases len - k,
{
    if prev_vals.contains(m[k]) {
        assert(prev_vals.to_set().contains(m[k]));
        let j = choose |j: nat| 0 <= j < k && m[j] == m[k];
        assert(m.dom().contains(j));
        assert(m.dom().contains(k));
        k
    } else {
        let next = prev_vals.push(m[k]);
        assert(next.to_set().finite());
        assert(next.len() == k + 1);
        assert forall |elt: nat| #[trigger] next.to_set().contains(elt) implies
            exists |j: nat| 0 <= j < k + 1 && m[j] == elt by {
            if elt == m[k] {
                assert(exists |j: nat| 0 <= j < k + 1 && m[j] == elt) by {
                    assert(0 <= k < k + 1 && m[k] == elt);
                }
            } else {
                assert(prev_vals.contains(elt));
                assert(prev_vals.to_set().contains(elt));
                let j = choose |j: nat| 0 <= j < k && m[j] == elt;
                assert(0 <= j < k + 1 && m[j] == elt);
            }
        }
        if k + 1 < len {
            pigeonhole_missing_idx_implies_double_helper(m, missing, len, next, (k + 1) as nat)
        } else {
            let all = Set::new(|i: nat| i < len);
            nat_set_size(all, len);
            assert forall |elt: nat| #[trigger] next.to_set().contains(elt) implies all.contains(elt) by {
                let j = choose |j: nat| 0 <= j < k + 1 && m[j] == elt;
                assert(j < len);
                assert(m.dom().contains(j));
            }
            assert(!next.contains(missing)) by {
                if next.contains(missing) {
                    assert(next.to_set().contains(missing));
                    let j = choose |j: nat| 0 <= j < k + 1 && m[j] == missing;
                    assert(m.dom().contains(j));
                }
            }
            distinct_seq_set_len(next);
            set_mismatch(all, next.to_set(), missing);
            proof_from_false()
        }
    }
}

}
