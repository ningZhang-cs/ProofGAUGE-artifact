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

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn tla_forall<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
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

// Package the family together with its common guard.
#[verifier(reject_recursive_types(T))]
#[verifier(reject_recursive_types(A))]
pub struct GuardedFamily<T, A> {
    pub guard: TempPred<T>,
    pub members: spec_fn(A) -> TempPred<T>,
}

pub open spec fn guarded_forall<T, A>(family: GuardedFamily<T, A>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| family.guard.satisfied_by(ex) ==>
        forall |a: A| #[trigger] (family.members)(a).satisfied_by(ex))
}

pub proof fn spec_entails_tla_forall<T, A>(spec: TempPred<T>, family: GuardedFamily<T, A>)
    requires forall |a: A| spec.entails(family.guard.implies(#[trigger] (family.members)(a))),
    ensures spec.entails(guarded_forall(family)),
{
    assert forall |ex: Execution<T>| spec.implies(guarded_forall(family)).satisfied_by(ex) by {
        if spec.satisfied_by(ex) && family.guard.satisfied_by(ex) {
            assert forall |a: A| #[trigger] (family.members)(a).satisfied_by(ex) by {
                assert(spec.entails(family.guard.implies((family.members)(a))));
                assert(spec.implies(family.guard.implies((family.members)(a))).satisfied_by(ex));
                implies_apply(ex, spec, family.guard.implies((family.members)(a)));
                implies_apply(ex, family.guard, (family.members)(a));
            }
        }
    }
}


}
