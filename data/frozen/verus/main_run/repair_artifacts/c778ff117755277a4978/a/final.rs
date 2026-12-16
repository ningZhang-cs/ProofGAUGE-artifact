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


pub open spec fn tla_forall_where<T, A>(selected: spec_fn(A) -> bool, p: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] selected(a) ==> p(a).satisfied_by(ex))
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

proof fn tla_forall_and_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>, selected: spec_fn(A) -> bool)
    ensures
        tla_forall(|a: A| a_to_p(a).and(q)) == tla_forall(a_to_p).and(q),
        tla_forall_where(selected, |a: A| a_to_p(a).and(q)) ==
            tla_forall_where(selected, a_to_p).and(TempPred::new(|ex: Execution<T>| (exists |a: A| #[trigger] selected(a)) ==> q.satisfied_by(ex))),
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

    let filtered_lhs = tla_forall_where(selected, f);
    let filtered_rhs = tla_forall_where(selected, a_to_p).and(
        TempPred::new(|ex: Execution<T>| (exists |a: A| #[trigger] selected(a)) ==> q.satisfied_by(ex))
    );
    assert(filtered_lhs.entails(filtered_rhs)) by {
        assert forall |ex: Execution<T>| filtered_lhs.satisfied_by(ex) implies filtered_rhs.satisfied_by(ex) by {
            assert forall |a: A| #[trigger] selected(a) implies a_to_p(a).satisfied_by(ex) by {
                assert(f(a).satisfied_by(ex));
            }
            if exists |a: A| #[trigger] selected(a) {
                let a = choose |a: A| #[trigger] selected(a);
                assert(f(a).satisfied_by(ex));
                assert(q.satisfied_by(ex));
            }
        }
    }
    assert(filtered_rhs.entails(filtered_lhs)) by {
        assert forall |ex: Execution<T>| filtered_rhs.satisfied_by(ex) implies filtered_lhs.satisfied_by(ex) by {
            assert forall |a: A| #[trigger] selected(a) implies f(a).satisfied_by(ex) by {
                assert(a_to_p(a).satisfied_by(ex));
                assert(exists |a: A| #[trigger] selected(a));
                assert(q.satisfied_by(ex));
            }
        }
    }
    temp_pred_equality(filtered_lhs, filtered_rhs);
}


}
