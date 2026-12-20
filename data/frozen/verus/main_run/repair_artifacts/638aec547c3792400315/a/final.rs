use vstd::prelude::*;

fn main() {}

verus!{

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

#[verifier(reject_recursive_types(T))]
pub struct TempPred<T> {
    pub guard: spec_fn(Execution<T>) -> bool,
    pub pred: spec_fn(Execution<T>) -> bool,
}

impl<T> TempPred<T> {

    pub open spec fn new(pred: spec_fn(Execution<T>) -> bool) -> Self {
        TempPred {
            guard: |ex: Execution<T>| true,
            pred: pred,
        }
    }

    pub open spec fn satisfied_by(self, execution: Execution<T>) -> bool {
        (self.guard)(execution) && (self.pred)(execution)
    }

    pub open spec fn and(self, other: Self) -> Self {
        TempPred {
            guard: |ex: Execution<T>| self.satisfied_by(ex),
            pred: |ex: Execution<T>| other.satisfied_by(ex),
        }
    }

    pub open spec fn guard_holds(self) -> Self {
        TempPred::new(|ex: Execution<T>| (self.guard)(ex))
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
    ensures
        spec.entails(p.and(q)),
        spec.entails(p.and(q).guard_holds()),
{
    assert forall |ex: Execution<T>| spec.implies(p.and(q)).satisfied_by(ex) by {
        if spec.satisfied_by(ex) {
            assert(spec.implies(p).satisfied_by(ex));
            assert(spec.implies(q).satisfied_by(ex));
            implies_apply(ex, spec, p);
            implies_apply(ex, spec, q);
        }
    }
    assert forall |ex: Execution<T>| spec.implies(p.and(q).guard_holds()).satisfied_by(ex) by {
        if spec.satisfied_by(ex) {
            assert(spec.implies(p).satisfied_by(ex));
            implies_apply(ex, spec, p);
        }
    }
}


}
