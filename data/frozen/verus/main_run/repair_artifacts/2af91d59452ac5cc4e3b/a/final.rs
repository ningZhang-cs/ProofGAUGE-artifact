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

// Runtime policy for choosing whether the zero-indexed case is included.
pub struct IndexPolicy { pub include_zero: bool }

pub fn make_index_policy(skip_zero: bool) -> (policy: IndexPolicy)
    ensures policy.include_zero == !skip_zero,
{
    IndexPolicy { include_zero: !skip_zero }
}

pub open spec fn indexed_forall<T>(policy: IndexPolicy, p: spec_fn(nat) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat|
        (policy.include_zero || i > 0) ==> #[trigger] p(i).satisfied_by(ex))
}

pub proof fn spec_entails_tla_forall<T>(spec: TempPred<T>, policy: IndexPolicy, a_to_p: spec_fn(nat) -> TempPred<T>)
    requires forall |i: nat| (policy.include_zero || i > 0) ==> spec.entails(#[trigger] a_to_p(i)),
    ensures spec.entails(indexed_forall(policy, a_to_p)),
{
    assert forall |ex: Execution<T>| spec.implies(indexed_forall(policy, a_to_p)).satisfied_by(ex) by {
        if spec.satisfied_by(ex) {
            assert forall |i: nat| (policy.include_zero || i > 0) ==> #[trigger] a_to_p(i).satisfied_by(ex) by {
                if policy.include_zero || i > 0 {
                    assert(spec.entails(a_to_p(i)));
                    assert(spec.implies(a_to_p(i)).satisfied_by(ex));
                    implies_apply(ex, spec, a_to_p(i));
                }
            }
        }
    }
}


}
