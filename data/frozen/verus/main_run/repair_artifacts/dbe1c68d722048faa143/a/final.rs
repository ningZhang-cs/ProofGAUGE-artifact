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


pub open spec fn tla_forall<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn tla_forall_unfold<T, A>(ex: Execution<T>, a_to_p: spec_fn(A) -> TempPred<T>)
    requires tla_forall(a_to_p).satisfied_by(ex),
    ensures forall |a| #[trigger] a_to_p(a).satisfied_by(ex),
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

proof fn tla_forall_and_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures
        tla_forall(|a: A| a_to_p(a).and(q)) == tla_forall(a_to_p).and(q),
        tla_forall(|a: A| q.and(a_to_p(a))) == q.and(tla_forall(a_to_p)),
{
    let f = |a: A| a_to_p(a).and(q);
    let lhs = tla_forall(f);
    let rhs = tla_forall(a_to_p).and(q);
    assert(lhs.entails(rhs)) by {
        assert forall |ex: Execution<T>| lhs.satisfied_by(ex) implies rhs.satisfied_by(ex) by {
            tla_forall_unfold(ex, f);
            let a: A = arbitrary();
            assert(f(a).satisfied_by(ex));
            assert forall |a: A| #[trigger] a_to_p(a).satisfied_by(ex) by {
                assert(f(a).satisfied_by(ex));
            }
        }
    }
    assert(rhs.entails(lhs)) by {
        assert forall |ex: Execution<T>| rhs.satisfied_by(ex) implies lhs.satisfied_by(ex) by {
            tla_forall_unfold(ex, a_to_p);
            assert forall |a: A| #[trigger] f(a).satisfied_by(ex) by {
                assert(a_to_p(a).satisfied_by(ex));
            }
        }
    }
    temp_pred_equality(lhs, rhs);

    let g = |a: A| q.and(a_to_p(a));
    let lhs_reversed = tla_forall(g);
    let rhs_reversed = q.and(tla_forall(a_to_p));
    assert(lhs_reversed.entails(rhs_reversed)) by {
        assert forall |ex: Execution<T>| lhs_reversed.satisfied_by(ex) implies rhs_reversed.satisfied_by(ex) by {
            tla_forall_unfold(ex, g);
            let a: A = arbitrary();
            assert(g(a).satisfied_by(ex));
            assert forall |a: A| #[trigger] a_to_p(a).satisfied_by(ex) by {
                assert(g(a).satisfied_by(ex));
            }
        }
    }
    assert(rhs_reversed.entails(lhs_reversed)) by {
        assert forall |ex: Execution<T>| rhs_reversed.satisfied_by(ex) implies lhs_reversed.satisfied_by(ex) by {
            tla_forall_unfold(ex, a_to_p);
            assert forall |a: A| #[trigger] g(a).satisfied_by(ex) by {
                assert(a_to_p(a).satisfied_by(ex));
            }
        }
    }
    temp_pred_equality(lhs_reversed, rhs_reversed);
}


}
