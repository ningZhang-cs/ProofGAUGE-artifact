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

proof fn tla_forall_not_equality<T>(a_to_p: spec_fn(nat) -> TempPred<T>, limit: nat)
    ensures
        tla_forall(|a: nat| TempPred::new(|ex: Execution<T>| a < limit ==> !a_to_p(a).satisfied_by(ex)))
            == not(tla_exists(|a: nat| TempPred::new(|ex: Execution<T>| a < limit && a_to_p(a).satisfied_by(ex)))),
        limit == 0 ==> valid(tla_forall(|a: nat| TempPred::new(|ex: Execution<T>| a < limit ==> !a_to_p(a).satisfied_by(ex)))),
{
    let f = |a: nat| TempPred::new(|ex: Execution<T>| a < limit ==> !a_to_p(a).satisfied_by(ex));
    let g = |a: nat| TempPred::new(|ex: Execution<T>| a < limit && a_to_p(a).satisfied_by(ex));
    let p = tla_forall(f);
    let q = not(tla_exists(g));
    assert forall |ex: Execution<T>| p.satisfied_by(ex) implies q.satisfied_by(ex) by {
        tla_forall_unfold(ex, f);
        if tla_exists(g).satisfied_by(ex) {
            let a = choose |a: nat| #[trigger] g(a).satisfied_by(ex);
            assert(f(a).satisfied_by(ex));
        }
    }
    assert(p.entails(q));
    assert forall |ex: Execution<T>| q.satisfied_by(ex) implies p.satisfied_by(ex) by {
        assert forall |a: nat| #[trigger] f(a).satisfied_by(ex) by {
            if a < limit && a_to_p(a).satisfied_by(ex) {
                assert(g(a).satisfied_by(ex));
                assert(tla_exists(g).satisfied_by(ex));
            }
        }
    }
    assert(q.entails(p));
    temp_pred_equality(p, q);
    if limit == 0 {
        assert forall |ex: Execution<T>| p.satisfied_by(ex) by {
            assert forall |a: nat| #[trigger] f(a).satisfied_by(ex) by {
                assert(!(a < limit));
            }
        }
    }
}


}
