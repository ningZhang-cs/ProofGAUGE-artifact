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

pub open spec fn tla_forall<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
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
proof fn tla_forall_not_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>)
    ensures tla_forall(|a: A| not(a_to_p(a))) == not(tla_exists(a_to_p)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn tla_forall_or_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_forall(|a: A| a_to_p(a).or(q)) == tla_forall(a_to_p).or(q),
	{
		unimplemented!()
	}

pub open spec fn tla_forall_below<T>(p: spec_fn(nat) -> TempPred<T>, bound: nat) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| i < bound ==> #[trigger] p(i).satisfied_by(ex))
}

pub open spec fn tla_exists_below<T>(p: spec_fn(nat) -> TempPred<T>, bound: nat) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| i < bound && #[trigger] p(i).satisfied_by(ex))
}

proof fn tla_forall_implies_equality1<T>(a_to_p: spec_fn(nat) -> TempPred<T>, q: TempPred<T>, bound: nat)
    ensures tla_forall_below(|i: nat| a_to_p(i).implies(q), bound) == tla_exists_below(a_to_p, bound).implies(q),
{
    assert forall |ex: Execution<T>| (tla_forall_below(|i: nat| a_to_p(i).implies(q), bound)).satisfied_by(ex) == (tla_exists_below(a_to_p, bound).implies(q)).satisfied_by(ex) by {
        if tla_exists_below(a_to_p, bound).satisfied_by(ex) {
            let i = choose |i: nat| i < bound && #[trigger] a_to_p(i).satisfied_by(ex);
            assert((|i: nat| a_to_p(i).implies(q))(i).satisfied_by(ex) || !tla_forall_below(|i: nat| a_to_p(i).implies(q), bound).satisfied_by(ex));
        }
        assert forall |i: nat| i < bound && tla_exists_below(a_to_p, bound).implies(q).satisfied_by(ex) implies #[trigger] a_to_p(i).implies(q).satisfied_by(ex) by {
            if a_to_p(i).satisfied_by(ex) { assert(tla_exists_below(a_to_p, bound).satisfied_by(ex)); }
        }
    }
    temp_pred_equality(tla_forall_below(|i: nat| a_to_p(i).implies(q), bound), tla_exists_below(a_to_p, bound).implies(q));
}


}
