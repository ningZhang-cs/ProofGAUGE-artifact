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
proof fn tla_forall_or_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_forall(|a: A| a_to_p(a).or(q)) == tla_forall(a_to_p).or(q),
	{
		unimplemented!()
	}

proof fn tla_forall_implies_equality2<T>(p: TempPred<T>, a_to_q: spec_fn(bool) -> TempPred<T>)
    ensures
        tla_forall(|a: bool| p.implies(a_to_q(a))) == p.implies(tla_forall(a_to_q)),
        forall |ex: Execution<T>| tla_forall(|a: bool| p.implies(a_to_q(a))).satisfied_by(ex)
            == ((p.satisfied_by(ex) ==> a_to_q(false).satisfied_by(ex))
                && (p.satisfied_by(ex) ==> a_to_q(true).satisfied_by(ex))),
{
    let f = |a: bool| p.implies(a_to_q(a));
    let left = tla_forall(f);
    let right = p.implies(tla_forall(a_to_q));
    assert forall |ex: Execution<T>| #[trigger] left.satisfied_by(ex) implies right.satisfied_by(ex) by {
        assert(left.satisfied_by(ex));
        assert(forall |a: bool| #[trigger] f(a).satisfied_by(ex));
        if p.satisfied_by(ex) {
            assert forall |a: bool| #[trigger] a_to_q(a).satisfied_by(ex) by {
                assert(f(a).satisfied_by(ex));
            }
        }
    }
    assert forall |ex: Execution<T>| #[trigger] right.satisfied_by(ex) implies left.satisfied_by(ex) by {
        assert(right.satisfied_by(ex));
        if p.satisfied_by(ex) { assert(tla_forall(a_to_q).satisfied_by(ex)); }
        assert forall |a: bool| #[trigger] f(a).satisfied_by(ex) by {
            if p.satisfied_by(ex) { assert(a_to_q(a).satisfied_by(ex)); }
        }
    }
    temp_pred_equality(left, right);
}

pub open spec fn fixed<T>(b: bool) -> TempPred<T> { TempPred::new(|_e: Execution<T>| b) }
pub open spec fn bool_case<T>(q_false: bool, q_true: bool, a: bool) -> TempPred<T> {
    fixed(if a { q_true } else { q_false })
}

proof fn bool_forall<T>(f: spec_fn(bool) -> TempPred<T>, ex: Execution<T>)
    ensures tla_forall(f).satisfied_by(ex) == (f(false).satisfied_by(ex) && f(true).satisfied_by(ex))
{
    if f(false).satisfied_by(ex) && f(true).satisfied_by(ex) {
        assert forall |a: bool| #[trigger] f(a).satisfied_by(ex) by {
            if a { assert(f(true).satisfied_by(ex)); } else { assert(f(false).satisfied_by(ex)); }
        }
    }
}

// Evaluate the distributed rule for the two possible Boolean indices.
fn eval_forall_implies<T>(p: bool, q_false: bool, q_true: bool, Ghost(ex): Ghost<Execution<T>>) -> (result: bool)
    ensures
        result == ((p ==> q_false) && (p ==> q_true)),
        result == tla_forall(|a: bool| fixed(p).implies(bool_case(q_false, q_true, a))).satisfied_by(ex),
{
    proof {
        let antecedent: TempPred<T> = fixed(p);
        let family = |a: bool| bool_case(q_false, q_true, a);
        tla_forall_implies_equality2(antecedent, family);
        bool_forall(|a: bool| fixed(p).implies(bool_case(q_false, q_true, a)), ex);
    }
    !p || (q_false && q_true)
}


}
