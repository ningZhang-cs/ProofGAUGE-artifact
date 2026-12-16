use vstd::prelude::*;

fn main() {}

verus!{

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn suffix(self, pos: nat) -> Self {
        Execution {
            nat_to_state: |i: nat| (self.nat_to_state)(i + pos),
        }
    }

}


#[verifier(reject_recursive_types(T))]
pub struct TempPred<T> {
    pub pred: spec_fn(Execution<T>) -> bool,
}

impl<T> TempPred<T> {

    pub open spec fn new(pred: spec_fn(Execution<T>) -> bool) -> Self {
        TempPred {
            pred: pred,
        }
    }

    pub open spec fn satisfied_by(self, execution: Execution<T>) -> bool {
        (self.pred)(execution)
    }

    pub open spec fn and(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) && other.satisfied_by(ex))
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn leads_to(self, other: Self) -> Self {
        always(self.implies(eventually(other)))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn later<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.satisfied_by(ex.suffix(1)))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn leads_to_unfold<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires p.leads_to(q).satisfied_by(ex),
    ensures forall |i: nat| p.implies(eventually(q)).satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn implies_apply<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_propagate_forwards<T>(ex: Execution<T>, p: TempPred<T>, i: nat)
    requires always(p).satisfied_by(ex),
    ensures always(p).satisfied_by(ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn eventually_proved_by_witness<T>(ex: Execution<T>, p: TempPred<T>, witness_idx: nat)
    requires p.satisfied_by(ex.suffix(witness_idx)),
    ensures eventually(p).satisfied_by(ex)
	{
		unimplemented!()
	}

spec fn eventually_choose_witness<T>(ex: Execution<T>, p: TempPred<T>) -> nat
    recommends exists |i| p.satisfied_by(#[trigger] ex.suffix(i)),
{
    let witness = choose |i| p.satisfied_by(#[trigger] ex.suffix(i));
    witness
}

	#[verifier::external_body]
proof fn next_preserves_inv_rec<T>(ex: Execution<T>, next: TempPred<T>, inv: TempPred<T>, i: nat)
    requires
        inv.satisfied_by(ex),
        forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)),
        forall |idx| inv.satisfied_by(#[trigger] ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx))
            ==> inv.satisfied_by(ex.suffix(idx + 1)),
    ensures inv.satisfied_by(ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn execution_equality<T>(ex1: Execution<T>, ex2: Execution<T>)
    requires forall |i: nat| #[trigger] (ex1.nat_to_state)(i) == (ex2.nat_to_state)(i),
    ensures ex1 == ex2,
	{
		unimplemented!()
	}

pub open spec fn all_prefix(f: spec_fn(nat) -> bool, n: nat) -> bool {
    forall |i: nat| i < n ==> #[trigger] f(i)
}

proof fn all_prefix_step(f: spec_fn(nat) -> bool, n: nat)
    ensures all_prefix(f, n + 1) == (all_prefix(f, n) && f(n))
{
    if all_prefix(f, n) && f(n) {
        assert forall |j: nat| j < n + 1 implies #[trigger] f(j) by {
            if j < n { assert(f(j)); } else { assert(j == n); }
        }
    }
    if all_prefix(f, n + 1) {
        assert(f(n));
        assert forall |j: nat| j < n implies #[trigger] f(j) by {
            assert(f(j));
        }
    }
}

pub open spec fn always_through<T>(p: TempPred<T>, n: nat) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| all_prefix(|i: nat| p.satisfied_by(ex.suffix(i)), n))
}

pub fn check_observations(values: &Vec<bool>) -> (result: bool)
    ensures result == all_prefix(|i: nat| values@[i as int], values@.len())
{
    let mut i: usize = 0;
    let mut result = true;
    while i < values.len()
        invariant
            i <= values.len(),
            result == all_prefix(|j: nat| values@[j as int], i as nat),
        decreases values.len() - i
    {
        proof {
            all_prefix_step(|j: nat| values@[j as int], i as nat);
        }
        result = result && values[i];
        i = i + 1;
    }
    result
}

pub proof fn leads_to_stable<T>(spec: TempPred<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, horizon: nat)
    requires
        spec.entails(always(q.and(next).implies(later(q)))),
        spec.entails(always(next)),
        spec.entails(p.leads_to(q)),
    ensures spec.entails(p.leads_to(always(q))),
        spec.entails(p.leads_to(always_through(q, horizon))),
{
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
        p.leads_to(always(q)).satisfied_by(ex) by {
        implies_apply(ex, spec, always(q.and(next).implies(later(q))));
        implies_apply(ex, spec, always(next));
        implies_apply(ex, spec, p.leads_to(q));
        assert(always(q.and(next).implies(later(q))).satisfied_by(ex));
        assert(always(next).satisfied_by(ex));
        assert(p.leads_to(q).satisfied_by(ex));
        leads_to_unfold(ex, p, q);
        assert forall |i: nat| p.implies(eventually(always(q))).satisfied_by(#[trigger] ex.suffix(i)) by {
            let start = ex.suffix(i);
            if p.satisfied_by(start) {
                implies_apply(start, p, eventually(q));
                let j = eventually_choose_witness(start, q);
                let base = start.suffix(j);
                assert(q.satisfied_by(base));
                always_propagate_forwards(ex, next, i);
                always_propagate_forwards(start, next, j);
                always_propagate_forwards(ex, q.and(next).implies(later(q)), i);
                always_propagate_forwards(start, q.and(next).implies(later(q)), j);
                assert forall |k: nat| q.satisfied_by(#[trigger] base.suffix(k)) && next.satisfied_by(base.suffix(k))
                    implies q.satisfied_by(base.suffix(k + 1)) by {
                    let cur = base.suffix(k);
                    assert(q.and(next).satisfied_by(cur));
                    implies_apply(cur, q.and(next), later(q));
                    assert forall |n: nat| #[trigger] (cur.suffix(1).nat_to_state)(n) == (base.suffix(k + 1).nat_to_state)(n) by {};
                    execution_equality(cur.suffix(1), base.suffix(k + 1));
                }
                assert forall |k: nat| #[trigger] q.satisfied_by(base.suffix(k)) by {
                    next_preserves_inv_rec(base, next, q, k);
                }
                assert(always(q).satisfied_by(base));
                eventually_proved_by_witness(start, always(q), j);
            }
        }
    }
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
        p.leads_to(always_through(q, horizon)).satisfied_by(ex) by {
        assert(p.leads_to(always(q)).satisfied_by(ex));
        leads_to_unfold(ex, p, always(q));
        assert forall |i: nat| p.implies(eventually(always_through(q, horizon))).satisfied_by(#[trigger] ex.suffix(i)) by {
            let start = ex.suffix(i);
            if p.satisfied_by(start) {
                implies_apply(start, p, eventually(always(q)));
                let j = eventually_choose_witness(start, always(q));
                let base = start.suffix(j);
                assert(always(q).satisfied_by(base));
                assert forall |k: nat| k < horizon implies #[trigger] q.satisfied_by(base.suffix(k)) by {
                }
                assert(always_through(q, horizon).satisfied_by(base));
                eventually_proved_by_witness(start, always_through(q, horizon), j);
            }
        }
    }
}


}
