use vstd::prelude::*;

fn main() {}

verus!{

pub type StatePred<T> = spec_fn(T) -> bool;

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn head(self) -> T {
        (self.nat_to_state)(0)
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

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn lift_state<T>(state_pred: StatePred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| state_pred(ex.head()))
}

pub open spec fn tla_exists<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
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

proof fn tla_exists_equality<T>(f: spec_fn(nat, T) -> bool, limit: nat, ex: Execution<T>)
    ensures lift_state(|t| exists |a: nat| a < limit && #[trigger] f(a, t))
        == tla_exists(|a: nat| lift_state(|t| a < limit && f(a, t))),
        limit == 0 ==> !tla_exists(|a: nat| lift_state(|t| a < limit && f(a, t))).satisfied_by(ex),
{
    let p = lift_state(|t| exists |a: nat| a < limit && #[trigger] f(a, t));
    let g = |a: nat| lift_state(|t| a < limit && f(a, t));
    let q = tla_exists(g);
    assert forall |ex: Execution<T>| p.satisfied_by(ex) implies q.satisfied_by(ex) by {
        let a = choose |a: nat| a < limit && #[trigger] f(a, ex.head());
        assert(g(a).satisfied_by(ex));
        assert(exists |a: nat| #[trigger] g(a).satisfied_by(ex));
    }
    assert forall |ex: Execution<T>| q.satisfied_by(ex) implies p.satisfied_by(ex) by {
        let a = choose |a: nat| #[trigger] g(a).satisfied_by(ex);
        assert(a < limit && f(a, ex.head()));
        assert(exists |a: nat| a < limit && #[trigger] f(a, ex.head()));
    }
    temp_pred_equality(p, q);
    if limit == 0 {
        assert(!q.satisfied_by(ex)) by {
            if q.satisfied_by(ex) {
                let a = choose |a: nat| #[trigger] g(a).satisfied_by(ex);
                assert(a < limit);
            }
        }
    }
}


}
