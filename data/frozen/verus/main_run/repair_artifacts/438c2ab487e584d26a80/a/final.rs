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

// A fallback obligation makes an empty selection meaningful to callers.
pub open spec fn selected_forall_or_fallback<T, A>(selected: spec_fn(A) -> bool, p: spec_fn(A) -> TempPred<T>, fallback: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>|
        (forall |a: A| selected(a) ==> #[trigger] p(a).satisfied_by(ex))
        && (!(exists |a: A| #[trigger] selected(a)) ==> fallback.satisfied_by(ex)))
}

pub proof fn spec_entails_tla_forall<T, A>(spec: TempPred<T>, selected: spec_fn(A) -> bool, a_to_p: spec_fn(A) -> TempPred<T>, fallback: TempPred<T>)
    requires
        forall |a: A| selected(a) ==> spec.entails(#[trigger] a_to_p(a)),
        !(exists |a: A| #[trigger] selected(a)) ==> spec.entails(fallback),
    ensures spec.entails(selected_forall_or_fallback(selected, a_to_p, fallback)),
{
    assert forall |ex: Execution<T>| spec.implies(selected_forall_or_fallback(selected, a_to_p, fallback)).satisfied_by(ex) by {
        if spec.satisfied_by(ex) {
            assert forall |a: A| selected(a) ==> #[trigger] a_to_p(a).satisfied_by(ex) by {
                if selected(a) {
                    assert(spec.entails(a_to_p(a)));
                    assert(spec.implies(a_to_p(a)).satisfied_by(ex));
                    implies_apply(ex, spec, a_to_p(a));
                }
            }
            if !(exists |a: A| #[trigger] selected(a)) {
                assert(spec.entails(fallback));
                assert(spec.implies(fallback).satisfied_by(ex));
                implies_apply(ex, spec, fallback);
            }
        }
    }
}


}
