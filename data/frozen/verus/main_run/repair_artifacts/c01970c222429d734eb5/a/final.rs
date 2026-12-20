use vstd::prelude::*;

fn main() {}

verus!{

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

#[verifier(reject_recursive_types(T))]
pub struct TempPred<T> {
    pub pred: spec_fn(Execution<T>) -> bool,
}

pub open spec fn both_samples(p0: bool, q0: bool, p1: bool, q1: bool) -> bool {
    p0 && q0 && p1 && q1
}

// A monitor accepts a pair of consecutive samples only when both checks pass at each.
pub fn monitor_two_samples(p0: bool, q0: bool, p1: bool, q1: bool) -> (accepted: bool)
    ensures accepted == both_samples(p0, q0, p1, q1),
{
    p0 && q0 && p1 && q1
}

pub open spec fn next_execution<T>(ex: Execution<T>) -> Execution<T> {
    Execution { nat_to_state: |n: nat| (ex.nat_to_state)((n + 1) as nat) }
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
        TempPred::new(|ex: Execution<T>| both_samples(
            self.satisfied_by(ex), other.satisfied_by(ex),
            self.satisfied_by(next_execution(ex)), other.satisfied_by(next_execution(ex))))
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn implies_apply<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
	{
		unimplemented!()
	}

pub proof fn entails_and_temp<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        spec.entails(p),
        spec.entails(q),
        spec.entails(TempPred::new(|ex: Execution<T>| p.satisfied_by(next_execution(ex)))),
        spec.entails(TempPred::new(|ex: Execution<T>| q.satisfied_by(next_execution(ex)))),
    ensures spec.entails(p.and(q)),
{
    assert forall |ex: Execution<T>| spec.implies(p.and(q)).satisfied_by(ex) by {
        if spec.satisfied_by(ex) {
            assert(spec.implies(p).satisfied_by(ex));
            assert(spec.implies(q).satisfied_by(ex));
            implies_apply(ex, spec, p);
            implies_apply(ex, spec, q);
            let next_p = TempPred::new(|e: Execution<T>| p.satisfied_by(next_execution(e)));
            let next_q = TempPred::new(|e: Execution<T>| q.satisfied_by(next_execution(e)));
            assert(spec.implies(next_p).satisfied_by(ex));
            assert(spec.implies(next_q).satisfied_by(ex));
            implies_apply(ex, spec, next_p);
            implies_apply(ex, spec, next_q);
        }
    }
}


}
