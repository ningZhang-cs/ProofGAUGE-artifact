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

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn leads_to(self, other: Self) -> Self {
        always(self.implies(eventually(other)))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually_within<T>(temp_pred: TempPred<T>, limit: nat) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| i <= limit && #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn eventually_proved_by_witness<T>(ex: Execution<T>, p: TempPred<T>, witness_idx: nat)
    requires p.satisfied_by(ex.suffix(witness_idx)),
    ensures eventually(p).satisfied_by(ex)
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

pub proof fn leads_to_self_temp<T>(p: TempPred<T>, limit: nat)
    ensures
        valid(p.leads_to(p)),
        valid(always(p.implies(eventually_within(p, limit)))),
{
    assert forall |ex: Execution<T>| p.leads_to(p).satisfied_by(ex) by {
        assert forall |i: nat| p.implies(eventually(p)).satisfied_by(ex.suffix(i)) by {
            let suffix = ex.suffix(i);
            if p.satisfied_by(suffix) {
                assert forall |j: nat| #[trigger] (suffix.nat_to_state)(j) == (suffix.suffix(0).nat_to_state)(j) by {};
                execution_equality(suffix, suffix.suffix(0));
                eventually_proved_by_witness(suffix, p, 0);
            }
        }
    }
    assert forall |ex: Execution<T>| always(p.implies(eventually_within(p, limit))).satisfied_by(ex) by {
        assert forall |i: nat| p.implies(eventually_within(p, limit)).satisfied_by(ex.suffix(i)) by {
            let suffix = ex.suffix(i);
            if p.satisfied_by(suffix) {
                assert forall |j: nat| #[trigger] (suffix.nat_to_state)(j) == (suffix.suffix(0).nat_to_state)(j) by {};
                execution_equality(suffix, suffix.suffix(0));
                assert(p.satisfied_by(suffix.suffix(0)));
                assert(exists |j: nat| j <= limit && p.satisfied_by(suffix.suffix(j))) by {
                    assert(0nat <= limit && p.satisfied_by(suffix.suffix(0)));
                }
            }
        }
    }
}


}
