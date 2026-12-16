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


pub open spec fn tla_forall<T, A>(domain: Set<A>, a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| domain.contains(a) ==> #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn tla_forall_unfold<T, A>(ex: Execution<T>, domain: Set<A>, a_to_p: spec_fn(A) -> TempPred<T>)
    requires tla_forall(domain, a_to_p).satisfied_by(ex),
    ensures forall |a| domain.contains(a) ==> #[trigger] a_to_p(a).satisfied_by(ex),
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

proof fn tla_forall_and_equality<T, A>(domain: Set<A>, witness: A, a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    requires domain.contains(witness),
    ensures tla_forall(domain, |a: A| a_to_p(a).and(q)) == tla_forall(domain, a_to_p).and(q),
{
    let f = |a: A| a_to_p(a).and(q);
    let left = tla_forall(domain, f);
    let right = tla_forall(domain, a_to_p).and(q);
    assert(left.entails(right)) by {
        assert forall |ex: Execution<T>| left.satisfied_by(ex) implies right.satisfied_by(ex) by {
            tla_forall_unfold(ex, domain, f);
            let a: A = witness;
            assert(f(a).satisfied_by(ex));
            assert(a_to_p(a).and(q).satisfied_by(ex));
            assert forall |a: A| domain.contains(a) implies #[trigger] a_to_p(a).satisfied_by(ex) by {
                assert(f(a).satisfied_by(ex));
                assert(a_to_p(a).and(q).satisfied_by(ex));
            }
        }
    }
    assert(right.entails(left)) by {
        assert forall |ex: Execution<T>| right.satisfied_by(ex) implies left.satisfied_by(ex) by {
            tla_forall_unfold(ex, domain, a_to_p);
            assert forall |a: A| domain.contains(a) implies #[trigger] a_to_p(a).and(q).satisfied_by(ex) by {
                assert(a_to_p(a).satisfied_by(ex));
            }
        }
    }
    temp_pred_equality(left, right);
}


}
