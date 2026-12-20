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

    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn leads_to(self, other: Self) -> Self {
        always(self.implies(eventually(other)))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn leads_to_unfold<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires p.leads_to(q).satisfied_by(ex),
    ensures forall |i: nat| p.implies(eventually(q)).satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn implies_apply<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn eventually_proved_by_witness<T>(ex: Execution<T>, p: TempPred<T>, witness_idx: nat)
    requires p.satisfied_by(ex.suffix(witness_idx)),
    ensures eventually(p).satisfied_by(ex)
	{
		unimplemented!()
	}

spec fn eventually_choose_witness<T>(ex: Execution<T>, p: TempPred<T>) -> nat
    recommends exists |i| p.satisfied_by(#[trigger] ex.suffix(i)),
{
    let witness = choose |i| p.satisfied_by(#[trigger] ex.suffix(i));
    witness
}

	#[verifier::external_body]
pub proof fn execution_equality<T>(ex1: Execution<T>, ex2: Execution<T>)
    requires forall |i: nat| #[trigger] (ex1.nat_to_state)(i) == (ex2.nat_to_state)(i),
    ensures ex1 == ex2,
	{
		unimplemented!()
	}

pub open spec fn eventually_within<T>(pred: TempPred<T>, bound: nat) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| i <= bound && #[trigger] pred.satisfied_by(ex.suffix(i)))
}

pub proof fn leads_to_framed_by_or<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires spec.entails(p.leads_to(q)),
    ensures
        spec.entails(p.or(r).leads_to(q.or(r))),
        spec.entails(r.implies(eventually_within(q.or(r), 0))),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies p.or(r).leads_to(q.or(r)).satisfied_by(ex) by {
        assert(spec.implies(p.leads_to(q)).satisfied_by(ex));
        implies_apply(ex, spec, p.leads_to(q));
        leads_to_unfold(ex, p, q);
        assert forall |i: nat| p.or(r).implies(eventually(q.or(r))).satisfied_by(#[trigger] ex.suffix(i)) by {
            let current = ex.suffix(i);
            if p.or(r).satisfied_by(current) {
                if r.satisfied_by(current) {
                    assert forall |j: nat| #[trigger] (current.suffix(0).nat_to_state)(j) == (current.nat_to_state)(j) by {};
                    execution_equality(current.suffix(0), current);
                    assert(q.or(r).satisfied_by(current.suffix(0)));
                    eventually_proved_by_witness(current, q.or(r), 0);
                } else {
                    assert(p.satisfied_by(current));
                    implies_apply(current, p, eventually(q));
                    let witness = eventually_choose_witness(current, q);
                    assert(q.satisfied_by(current.suffix(witness)));
                    assert(q.or(r).satisfied_by(current.suffix(witness)));
                    eventually_proved_by_witness(current, q.or(r), witness);
                }
            }
        }
    }
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies r.implies(eventually_within(q.or(r), 0)).satisfied_by(ex) by {
        if r.satisfied_by(ex) {
            assert forall |j: nat| #[trigger] (ex.suffix(0).nat_to_state)(j) == (ex.nat_to_state)(j) by {};
            execution_equality(ex.suffix(0), ex);
            assert(q.or(r).satisfied_by(ex.suffix(0)));
            assert(exists |i: nat| i <= 0 && #[trigger] q.or(r).satisfied_by(ex.suffix(i))) by {
                assert(0nat <= 0 && q.or(r).satisfied_by(ex.suffix(0)));
            }
        }
    }
}


}
