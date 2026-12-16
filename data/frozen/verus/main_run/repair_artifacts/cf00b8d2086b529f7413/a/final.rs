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


// File: rules.rs
spec fn eventually_choose_witness<T>(ex: Execution<T>, p: TempPred<T>) -> nat
    recommends exists |i| p.satisfied_by(#[trigger] ex.suffix(i)),
{
    let witness = choose |i| p.satisfied_by(#[trigger] ex.suffix(i));
    witness
}


#[verifier::external_body]
proof fn always_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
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
proof fn eventually_proved_by_witness<T>(ex: Execution<T>, p: TempPred<T>, witness_idx: nat)
    requires p.satisfied_by(ex.suffix(witness_idx)),
    ensures eventually(p).satisfied_by(ex)
	{
		unimplemented!()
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

// The runtime monitor accepts a completed right-hand goal immediately,
// or the left-hand goal when its accompanying invariant still holds.
pub open spec fn progress_complete_spec(q1: bool, p2: bool, q2: bool) -> bool {
    q2 || (q1 && p2)
}

pub fn progress_complete(q1: bool, p2: bool, q2: bool) -> (done: bool)
    ensures done == progress_complete_spec(q1, p2, q2),
{
    q2 || (q1 && p2)
}

pub open spec fn completion<T>(q1: TempPred<T>, p2: TempPred<T>, q2: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| progress_complete_spec(q1.satisfied_by(ex), p2.satisfied_by(ex), q2.satisfied_by(ex)))
}

pub proof fn transform_leads_to_with_until<T>(spec: TempPred<T>, next: TempPred<T>, p1: TempPred<T>, q1: TempPred<T>, p2: TempPred<T>, q2: TempPred<T>)
    requires
        spec.entails(p1.leads_to(q1)),
        spec.entails(always(p2.and(next).implies(later(p2).or(later(q2))))),
        spec.entails(always(next)),
    ensures
        spec.entails(p1.and(p2).or(q2).leads_to(completion(q1, p2, q2))),
{
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
        p1.and(p2).leads_to((q1.and(p2)).or(q2)).satisfied_by(ex) by {
        assert(spec.implies(p1.leads_to(q1)).satisfied_by(ex));
        assert(spec.implies(always(p2.and(next).implies(later(p2).or(later(q2))))).satisfied_by(ex));
        assert(spec.implies(always(next)).satisfied_by(ex));
        implies_apply(ex, spec, p1.leads_to(q1));
        implies_apply(ex, spec, always(p2.and(next).implies(later(p2).or(later(q2)))));
        implies_apply(ex, spec, always(next));
        always_p_or_eventually_q(ex, next, p2, q2);
        always_unfold(ex, p1.implies(eventually(q1)));
        always_unfold(ex, p2.implies(always(p2).or(eventually(q2))));
        assert forall |i: nat| p1.and(p2).implies(eventually((q1.and(p2)).or(q2))).satisfied_by(#[trigger] ex.suffix(i)) by {
            let s = ex.suffix(i);
            if p1.and(p2).satisfied_by(s) {
                implies_apply(s, p1, eventually(q1));
                implies_apply(s, p2, always(p2).or(eventually(q2)));
                assert(eventually(q1).satisfied_by(s));
                assert(always(p2).or(eventually(q2)).satisfied_by(s));
                if always(p2).satisfied_by(s) {
                    let j = eventually_choose_witness(s, q1);
                    assert(q1.satisfied_by(s.suffix(j)));
                    assert(p2.satisfied_by(s.suffix(j)));
                    eventually_proved_by_witness(s, (q1.and(p2)).or(q2), j);
                } else {
                    let j = eventually_choose_witness(s, q2);
                    assert(q2.satisfied_by(s.suffix(j)));
                    eventually_proved_by_witness(s, (q1.and(p2)).or(q2), j);
                }
            }
        }
    }
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
        p1.and(p2).or(q2).leads_to(completion(q1, p2, q2)).satisfied_by(ex) by {
        always_unfold(ex, p1.and(p2).implies(eventually((q1.and(p2)).or(q2))));
        assert forall |i: nat| p1.and(p2).or(q2).implies(eventually(completion(q1, p2, q2))).satisfied_by(#[trigger] ex.suffix(i)) by {
            let s = ex.suffix(i);
            if q2.satisfied_by(s) {
                assert(s.suffix(0).nat_to_state =~= s.nat_to_state);
                assert(s.suffix(0) == s);
                eventually_proved_by_witness(s, completion(q1, p2, q2), 0);
            } else if p1.and(p2).satisfied_by(s) {
                implies_apply(s, p1.and(p2), eventually((q1.and(p2)).or(q2)));
                let j = eventually_choose_witness(s, (q1.and(p2)).or(q2));
                assert(completion(q1, p2, q2).satisfied_by(s.suffix(j)));
                eventually_proved_by_witness(s, completion(q1, p2, q2), j);
            }
        }
    }
}


}
