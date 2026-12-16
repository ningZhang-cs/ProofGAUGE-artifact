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

    pub open spec fn implies(self, other: Self) -> Implication<T> {
        Implication { premise: self, conclusion: other }
    }

}


// Keep both sides of an implication available to clients that compose rules.
#[verifier(reject_recursive_types(T))]
pub struct Implication<T> {
    pub premise: TempPred<T>,
    pub conclusion: TempPred<T>,
}

impl<T> Implication<T> {
    pub open spec fn as_pred(self) -> TempPred<T> {
        TempPred::new(|ex: Execution<T>| self.premise.satisfied_by(ex) ==> self.conclusion.satisfied_by(ex))
    }
}

pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}


// File: rules.rs
	#[verifier::external_body]
proof fn always_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

proof fn implies_apply_with_always<T>(ex: Execution<T>, rule: Implication<T>)
    requires
        always(rule.as_pred()).satisfied_by(ex),
        always(rule.premise).satisfied_by(ex),
    ensures always(rule.conclusion).satisfied_by(ex),
{
    always_unfold(ex, rule.as_pred());
    always_unfold(ex, rule.premise);
    assert forall |i: nat| rule.conclusion.satisfied_by(#[trigger] ex.suffix(i)) by {
        assert(rule.as_pred().satisfied_by(ex.suffix(i)));
        assert(rule.premise.satisfied_by(ex.suffix(i)));
    }
}


}
