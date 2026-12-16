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

// A family carries its index domain together with the indexed predicates.
#[verifier(reject_recursive_types(T))]
#[verifier(reject_recursive_types(A))]
pub struct PredFamily<T, A> {
    pub contains: spec_fn(A) -> bool,
    pub at: spec_fn(A) -> TempPred<T>,
}

pub open spec fn tla_forall<T, A>(family: PredFamily<T, A>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A|
        (family.contains)(a) ==> #[trigger] (family.at)(a).satisfied_by(ex))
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
proof fn tla_forall_or_equality<T, A>(family: PredFamily<T, A>, q: TempPred<T>)
    requires exists |a: A| #[trigger] (family.contains)(a),
    ensures tla_forall(PredFamily { contains: family.contains, at: |a: A| (family.at)(a).or(q) })
        == tla_forall(family).or(q),
	{
		unimplemented!()
	}

proof fn tla_forall_implies_equality2<T, A>(p: TempPred<T>, family: PredFamily<T, A>)
    ensures tla_forall(PredFamily { contains: family.contains, at: |a: A| p.implies((family.at)(a)) })
        == p.implies(tla_forall(family)),
{
    let mapped = PredFamily { contains: family.contains, at: |a: A| p.implies((family.at)(a)) };
    let left = tla_forall(mapped);
    let right = p.implies(tla_forall(family));
    assert forall |ex: Execution<T>| left.satisfied_by(ex) implies right.satisfied_by(ex) by {
        if p.satisfied_by(ex) {
            assert forall |a: A| (family.contains)(a) implies #[trigger] (family.at)(a).satisfied_by(ex) by {
                assert((mapped.at)(a).satisfied_by(ex));
                assert(p.implies((family.at)(a)).satisfied_by(ex));
            }
        }
    }
    assert forall |ex: Execution<T>| right.satisfied_by(ex) implies left.satisfied_by(ex) by {
        assert forall |a: A| (family.contains)(a) implies #[trigger] p.implies((family.at)(a)).satisfied_by(ex) by {
            if p.satisfied_by(ex) {
                assert(tla_forall(family).satisfied_by(ex));
                assert((family.at)(a).satisfied_by(ex));
            }
        }
    }
    temp_pred_equality(left, right);
}


}
