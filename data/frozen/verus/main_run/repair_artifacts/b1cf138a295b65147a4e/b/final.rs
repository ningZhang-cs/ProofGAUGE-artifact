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

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// A finite observation window includes its starting state and all states
// through the requested number of transitions.
pub open spec fn in_horizon(index: nat, horizon: nat) -> bool {
    index <= horizon
}

pub fn is_in_horizon(index: u64, horizon: u64) -> (result: bool)
    ensures result == in_horizon(index as nat, horizon as nat),
{
    index <= horizon
}

pub open spec fn always_through<T>(p: TempPred<T>, horizon: nat) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat|
        in_horizon(i, horizon) ==> #[trigger] p.satisfied_by(ex.suffix(i)))
}

// File: rules.rs
	#[verifier::external_body]
proof fn always_to_current<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures p.satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn temp_pred_equality<T>(p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        q.entails(p),
    ensures p == q,
	{
		unimplemented!()
	}

proof fn p_and_always_p_equals_always_p<T>(p: TempPred<T>, horizon: nat)
    ensures p.and(always_through(p, horizon)) == always_through(p, horizon),
{
    assert(p.and(always_through(p, horizon)).entails(always_through(p, horizon)));
    assert forall |ex: Execution<T>| always_through(p, horizon).satisfied_by(ex)
        implies p.and(always_through(p, horizon)).satisfied_by(ex) by {
        assert(in_horizon(0, horizon));
        assert(p.satisfied_by(ex.suffix(0)));
        assert(ex.suffix(0).nat_to_state =~= ex.nat_to_state);
        assert(ex.suffix(0) == ex);
    }
    assert(always_through(p, horizon).entails(p.and(always_through(p, horizon))));
    temp_pred_equality(p.and(always_through(p, horizon)), always_through(p, horizon));
}


}
