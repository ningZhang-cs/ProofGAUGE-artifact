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

pub open spec fn tla_forall<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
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
pub proof fn tla_forall_always_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>)
    ensures tla_forall(|a: A| always(a_to_p(a))) == always(tla_forall(a_to_p)),
	{
		unimplemented!()
	}

// A named family makes the index-to-predicate mapping an explicit API value.
#[verifier(reject_recursive_types(T))]
#[verifier(reject_recursive_types(A))]
pub struct PredFamily<T, A> {
    pub at: spec_fn(A) -> TempPred<T>,
}

pub proof fn tla_forall_always_equality_variant<T, A>(a_to_always: PredFamily<T, A>, a_to_p: PredFamily<T, A>)
    requires forall |a: A| #![trigger (a_to_always.at)(a)] (a_to_always.at)(a).entails(always((a_to_p.at)(a))) && always((a_to_p.at)(a)).entails((a_to_always.at)(a)),
    ensures tla_forall(a_to_always.at) == always(tla_forall(a_to_p.at)),
{
    let mapped = |a: A| always((a_to_p.at)(a));
    assert forall |a: A| #[trigger] (a_to_always.at)(a).entails(mapped(a)) && mapped(a).entails((a_to_always.at)(a)) by {
        assert((a_to_always.at)(a).entails(mapped(a)) && mapped(a).entails((a_to_always.at)(a)));
    }
    a_to_temp_pred_equality(a_to_always.at, mapped);
    tla_forall_always_equality(a_to_p.at);
}

}
