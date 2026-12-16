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
proof fn always_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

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

pub proof fn tla_forall_always_equality<T, A>(
    a_to_p: spec_fn(A) -> TempPred<T>,
    a_to_q: spec_fn(A) -> TempPred<T>,
)
    ensures
        tla_forall(|a: A| always(a_to_p(a))) == always(tla_forall(a_to_p)),
        (forall |a: A| #[trigger] a_to_p(a).entails(a_to_q(a))) ==>
            tla_forall(|a: A| always(a_to_p(a))).entails(always(tla_forall(a_to_q))),
{
    let family = |a: A| always(a_to_p(a));
    let left = tla_forall(family);
    let right = always(tla_forall(a_to_p));
    assert(left.entails(right)) by {
        assert forall |ex: Execution<T>| left.satisfied_by(ex) implies right.satisfied_by(ex) by {
            tla_forall_unfold(ex, family);
            assert forall |i: nat| tla_forall(a_to_p).satisfied_by(#[trigger] ex.suffix(i)) by {
                assert forall |a: A| #[trigger] a_to_p(a).satisfied_by(ex.suffix(i)) by {
                    assert(family(a).satisfied_by(ex));
                    assert(always(a_to_p(a)).satisfied_by(ex));
                    always_unfold(ex, a_to_p(a));
                }
            }
        }
    }
    assert(right.entails(left)) by {
        assert forall |ex: Execution<T>| right.satisfied_by(ex) implies left.satisfied_by(ex) by {
            always_unfold(ex, tla_forall(a_to_p));
            assert forall |a: A| #[trigger] always(a_to_p(a)).satisfied_by(ex) by {
                assert forall |i: nat| a_to_p(a).satisfied_by(#[trigger] ex.suffix(i)) by {
                    tla_forall_unfold(ex.suffix(i), a_to_p);
                }
            }
        }
    }
    temp_pred_equality(left, right);
    if forall |a: A| #[trigger] a_to_p(a).entails(a_to_q(a)) {
        assert forall |ex: Execution<T>| left.satisfied_by(ex) implies
            always(tla_forall(a_to_q)).satisfied_by(ex) by {
            tla_forall_unfold(ex, family);
            assert forall |i: nat| tla_forall(a_to_q).satisfied_by(#[trigger] ex.suffix(i)) by {
                assert forall |a: A| #[trigger] a_to_q(a).satisfied_by(ex.suffix(i)) by {
                    assert(family(a).satisfied_by(ex));
                    assert(always(a_to_p(a)).satisfied_by(ex));
                    always_unfold(ex, a_to_p(a));
                    assert(a_to_p(a).satisfied_by(ex.suffix(i)));
                    assert(a_to_p(a).entails(a_to_q(a)));
                    assert(a_to_p(a).implies(a_to_q(a)).satisfied_by(ex.suffix(i)));
                }
            }
        }
    }
}


}
