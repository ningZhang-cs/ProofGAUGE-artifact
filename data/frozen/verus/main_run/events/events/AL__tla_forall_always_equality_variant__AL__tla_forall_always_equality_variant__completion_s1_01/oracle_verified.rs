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

// Position immediately after a given observation.
pub open spec fn next_position(pos: nat) -> nat {
    pos + 1
}

// Advance a runtime position when it can still be represented.
pub fn advance_position(pos: u64) -> (next: Option<u64>)
    ensures
        next.is_some() <==> pos < u64::MAX,
        next.is_some() ==> next.unwrap() as nat == next_position(pos as nat),
{
    if pos == u64::MAX { None } else { Some(pos + 1) }
}

// Require the predicate from the next observation onward.
pub open spec fn always_after<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(next_position(i))))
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

pub proof fn tla_forall_always_equality_variant<T, A>(a_to_always: spec_fn(A) -> TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| #![trigger a_to_always(a)] a_to_always(a).entails(always_after(a_to_p(a))) && always_after(a_to_p(a)).entails(a_to_always(a)),
    ensures tla_forall(a_to_always) == always_after(tla_forall(a_to_p)),
{
    let left = tla_forall(a_to_always);
    let right = always_after(tla_forall(a_to_p));
    assert(left.entails(right)) by {
        assert forall |ex: Execution<T>| left.satisfied_by(ex) implies right.satisfied_by(ex) by {
            assert forall |i: nat| #[trigger] tla_forall(a_to_p).satisfied_by(ex.suffix(next_position(i))) by {
                assert forall |a: A| #[trigger] a_to_p(a).satisfied_by(ex.suffix(next_position(i))) by {
                    assert(a_to_always(a).satisfied_by(ex));
                    assert(a_to_always(a).entails(always_after(a_to_p(a))));
                    assert(a_to_always(a).implies(always_after(a_to_p(a))).satisfied_by(ex));
                    assert(always_after(a_to_p(a)).satisfied_by(ex));
                }
            }
        }
    }
    assert(right.entails(left)) by {
        assert forall |ex: Execution<T>| right.satisfied_by(ex) implies left.satisfied_by(ex) by {
            assert forall |a: A| #[trigger] a_to_always(a).satisfied_by(ex) by {
                assert(always_after(a_to_p(a)).entails(a_to_always(a)));
                assert(always_after(a_to_p(a)).satisfied_by(ex)) by {
                    assert forall |i: nat| #[trigger] a_to_p(a).satisfied_by(ex.suffix(next_position(i))) by {
                        assert(tla_forall(a_to_p).satisfied_by(ex.suffix(next_position(i))));
                    }
                }
                assert(always_after(a_to_p(a)).implies(a_to_always(a)).satisfied_by(ex));
            }
        }
    }
    temp_pred_equality(left, right);
}

}
