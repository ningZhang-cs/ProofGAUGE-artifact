use vstd::prelude::*;

fn main() {}

verus!{

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

#[verifier(reject_recursive_types(T))]
pub struct TempPred<T> {
    pub pred: spec_fn(spec_fn(nat) -> T) -> bool,
}

impl<T> TempPred<T> {

    pub open spec fn new(pred: spec_fn(Execution<T>) -> bool) -> Self {
        TempPred {
            pred: |states: spec_fn(nat) -> T| pred(Execution { nat_to_state: states }),
        }
    }

    pub open spec fn from_states(pred: spec_fn(spec_fn(nat) -> T) -> bool) -> Self {
        TempPred { pred }
    }

    pub open spec fn satisfied_by(self, execution: Execution<T>) -> bool {
        (self.pred)(execution.nat_to_state)
    }

    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn not<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| !temp_pred.satisfied_by(ex))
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

	#[verifier::external_body]
proof fn a_to_temp_pred_equality<T, A>(p: spec_fn(A) -> TempPred<T>, q: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| #[trigger] p(a).entails(q(a)) && q(a).entails(p(a)),
    ensures p == q,
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn tla_exists_or_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_exists(|a: A| a_to_p(a).or(q)) == tla_exists(a_to_p).or(q),
	{
		unimplemented!()
	}

proof fn tla_exists_implies_equality1<T, A>(p_states: spec_fn(spec_fn(nat) -> T) -> bool, q_states: spec_fn(A) -> spec_fn(spec_fn(nat) -> T) -> bool)
    ensures ({
        let p = TempPred::from_states(p_states);
        let a_to_q = |a: A| TempPred::from_states(q_states(a));
        tla_exists(|a: A| p.implies(a_to_q(a))) == p.implies(tla_exists(a_to_q))
    }),
{
    let p = TempPred::from_states(p_states);
    let a_to_q = |a: A| TempPred::from_states(q_states(a));
    let f = |a: A| p.implies(a_to_q(a));
    let lhs = tla_exists(f);
    let rhs = p.implies(tla_exists(a_to_q));
    assert forall |ex: Execution<T>| lhs.satisfied_by(ex) implies rhs.satisfied_by(ex) by {
        if p.satisfied_by(ex) {
            let a = choose |a: A| #[trigger] f(a).satisfied_by(ex);
            assert(a_to_q(a).satisfied_by(ex));
        }
    }
    assert forall |ex: Execution<T>| rhs.satisfied_by(ex) implies lhs.satisfied_by(ex) by {
        if p.satisfied_by(ex) {
            let a = choose |a: A| #[trigger] a_to_q(a).satisfied_by(ex);
            assert(f(a).satisfied_by(ex));
            assert(exists |a: A| #[trigger] f(a).satisfied_by(ex));
        } else {
            let a: A = arbitrary();
            assert(f(a).satisfied_by(ex));
            assert(exists |a: A| #[trigger] f(a).satisfied_by(ex));
        }
    }
    temp_pred_equality(lhs, rhs);
}


}
