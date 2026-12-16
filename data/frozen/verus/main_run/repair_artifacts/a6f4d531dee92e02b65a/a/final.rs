use vstd::prelude::*;

fn main() {}

verus!{

pub type StatePred<T> = spec_fn(T) -> bool;

pub type ActionPred<T> = spec_fn(T, T) -> bool;

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn head(self) -> T {
        (self.nat_to_state)(0)
    }

    pub open spec fn head_next(self) -> T {
        (self.nat_to_state)(1)
    }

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

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn lift_state<T>(state_pred: StatePred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| state_pred(ex.head()))
}

pub open spec fn lift_action<T>(action_pred: ActionPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| action_pred(ex.head(), ex.head_next()))
}

pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
pub proof fn temp_pred_equality<T>(p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        q.entails(p),
    ensures p == q,
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn always_and_equality<T>(p: TempPred<T>, q: TempPred<T>)
    ensures always(p.and(q)) == always(p).and(always(q)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn entails_and_temp<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        spec.entails(p),
        spec.entails(q),
    ensures spec.entails(p.and(q)),
	{
		unimplemented!()
	}

// The runtime guard and its specification share the same decision rule.
pub open spec fn transition_allowed_spec(next_enabled: bool, source_invariant: bool, destination_invariant: bool) -> bool {
    next_enabled && source_invariant && destination_invariant
}

pub fn transition_allowed(next_enabled: bool, source_invariant: bool, destination_invariant: bool) -> (allowed: bool)
    ensures allowed == transition_allowed_spec(next_enabled, source_invariant, destination_invariant),
{
    next_enabled && source_invariant && destination_invariant
}

pub proof fn strengthen_next<T>(spec: TempPred<T>, next: ActionPred<T>, inv: StatePred<T>, next_and_inv: ActionPred<T>)
    requires
        spec.entails(always(lift_action(next))),
        spec.entails(always(lift_state(inv))),
        forall |s: T, t: T| #[trigger] next_and_inv(s, t) == transition_allowed_spec(next(s, t), inv(s), inv(t)),
    ensures spec.entails(always(lift_action(next_and_inv))),
{
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
        always(lift_action(next_and_inv)).satisfied_by(ex) by {
        assert(spec.implies(always(lift_action(next))).satisfied_by(ex));
        assert(spec.implies(always(lift_state(inv))).satisfied_by(ex));
        assert(always(lift_action(next)).satisfied_by(ex));
        assert(always(lift_state(inv)).satisfied_by(ex));
        assert forall |i: nat| #[trigger] lift_action(next_and_inv).satisfied_by(ex.suffix(i)) by {
            assert(lift_action(next).satisfied_by(ex.suffix(i)));
            assert(lift_state(inv).satisfied_by(ex.suffix(i)));
            assert(lift_state(inv).satisfied_by(ex.suffix((i + 1) as nat)));
            assert(ex.suffix(i).head_next() == ex.suffix((i + 1) as nat).head());
            assert(next_and_inv(ex.suffix(i).head(), ex.suffix(i).head_next())
                == transition_allowed_spec(next(ex.suffix(i).head(), ex.suffix(i).head_next()),
                    inv(ex.suffix(i).head()), inv(ex.suffix(i).head_next())));
        }
    }
}


}
