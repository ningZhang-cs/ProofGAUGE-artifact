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

    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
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


// Runtime monitor for a forward transition. A pending goal may arrive in either
// of the next two observations.
pub open spec fn progress_accepted(p: bool, next: bool, forward: bool, q1: bool, q2: bool) -> bool {
    !(p && next && forward) || q1 || q2
}

pub fn check_progress(p: bool, next: bool, forward: bool, q1: bool, q2: bool) -> (ok: bool)
    ensures ok == progress_accepted(p, next, forward, q1, q2),
{
    !(p && next && forward) || q1 || q2
}

pub open spec fn monitored_progress<T>(p: TempPred<T>, next: TempPred<T>, forward: TempPred<T>, q: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| progress_accepted(p.satisfied_by(ex), next.satisfied_by(ex), forward.satisfied_by(ex), later(q).satisfied_by(ex), later(later(q)).satisfied_by(ex)))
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
proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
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

pub proof fn wf1_variant_temp<T>(spec: TempPred<T>, next: TempPred<T>, forward: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        spec.entails(always(p.and(next).implies(later(p).or(later(q))))),
        spec.entails(always(monitored_progress(p, next, forward, q))),
        spec.entails(always(next)),
        spec.entails(always(p).leads_to(forward)),
    ensures spec.entails(p.leads_to(q)),
{
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies p.leads_to(q).satisfied_by(ex) by {
        assert(spec.implies(always(p.and(next).implies(later(p).or(later(q))))).satisfied_by(ex));
        implies_apply(ex, spec, always(p.and(next).implies(later(p).or(later(q)))));
        assert(spec.implies(always(monitored_progress(p, next, forward, q))).satisfied_by(ex));
        implies_apply(ex, spec, always(monitored_progress(p, next, forward, q)));
        assert(spec.implies(always(next)).satisfied_by(ex));
        implies_apply(ex, spec, always(next));
        assert(spec.implies(always(p).leads_to(forward)).satisfied_by(ex));
        implies_apply(ex, spec, always(p).leads_to(forward));
        assert(always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex));
        assert(always(monitored_progress(p, next, forward, q)).satisfied_by(ex));
        assert(always(next).satisfied_by(ex));
        assert(always(p).leads_to(forward).satisfied_by(ex));
        always_p_or_eventually_q(ex, next, p, q);
        assert forall |i: nat| p.satisfied_by(ex.suffix(i)) implies eventually(q).satisfied_by(ex.suffix(i)) by {
            let e = ex.suffix(i);
            assert(p.implies(always(p).or(eventually(q))).satisfied_by(e));
            if !eventually(q).satisfied_by(e) {
                assert(always(p).satisfied_by(e));
                leads_to_unfold(ex, always(p), forward);
                assert(always(p).implies(eventually(forward)).satisfied_by(e));
                implies_apply(e, always(p), eventually(forward));
                let j = eventually_choose_witness(e, forward);
                let ej = e.suffix(j);
                assert(forward.satisfied_by(ej));
                always_propagate_forwards(ex, monitored_progress(p, next, forward, q), i);
                always_propagate_forwards(ex, next, i);
                assert(p.satisfied_by(ej));
                assert(next.satisfied_by(ej));
                assert(monitored_progress(p, next, forward, q).satisfied_by(ej));
                if q.satisfied_by(ej.suffix(1)) {
                    assert forall |k: nat| #[trigger] (ej.suffix(1).nat_to_state)(k) == (e.suffix(j + 1).nat_to_state)(k) by {};
                    execution_equality(ej.suffix(1), e.suffix(j + 1));
                    eventually_proved_by_witness(e, q, j + 1);
                } else {
                    assert(q.satisfied_by(ej.suffix(1).suffix(1)));
                    assert forall |k: nat| #[trigger] (ej.suffix(1).suffix(1).nat_to_state)(k) == (e.suffix(j + 2).nat_to_state)(k) by {};
                    execution_equality(ej.suffix(1).suffix(1), e.suffix(j + 2));
                    eventually_proved_by_witness(e, q, j + 2);
                }
            }
        }
    }
}


}
