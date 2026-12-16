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

    pub open spec fn and(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) && other.satisfied_by(ex))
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

pub proof fn leads_to_always_enhance<T>(spec: TempPred<T>, inv: TempPred<T>, p: TempPred<T>, q1: TempPred<T>, q2: TempPred<T>)
    requires
        spec.entails(eventually(always(inv))),
        spec.entails(p.leads_to(always(q1))),
        q1.and(inv).entails(q2),
    ensures spec.entails(p.leads_to(always(q2))),
{
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies p.leads_to(always(q2)).satisfied_by(ex) by {
        assert(spec.implies(eventually(always(inv))).satisfied_by(ex));
        assert(spec.implies(p.leads_to(always(q1))).satisfied_by(ex));
        assert(eventually(always(inv)).satisfied_by(ex));
        let inv_start = eventually_choose_witness(ex, always(inv));
        assert(p.leads_to(always(q1)).satisfied_by(ex));
        assert forall |i: nat| p.implies(eventually(always(q2))).satisfied_by(#[trigger] ex.suffix(i)) by {
            let ei = ex.suffix(i);
            if p.satisfied_by(ei) {
                leads_to_unfold(ex, p, always(q1));
                implies_apply(ei, p, eventually(always(q1)));
                let q_start = eventually_choose_witness(ei, always(q1));
                let j: nat = (q_start + inv_start) as nat;
                execution_equality(ei.suffix(j), ei.suffix(q_start).suffix(inv_start));
                assert(always(q1).satisfied_by(ei.suffix(q_start)));
                assert(q1.satisfied_by(ei.suffix(j)));
                let eij = ei.suffix(j);
                assert forall |k: nat| q2.satisfied_by(#[trigger] eij.suffix(k)) by {
                    execution_equality(eij.suffix(k), ex.suffix((i+j+k) as nat));
                    execution_equality(ex.suffix((i+j+k) as nat), ex.suffix(inv_start).suffix((i+q_start+k) as nat));
                    assert(inv.satisfied_by(ex.suffix(inv_start).suffix((i+q_start+k) as nat)));
                    execution_equality(eij.suffix(k), ei.suffix(q_start).suffix((inv_start+k) as nat));
                    assert(q1.satisfied_by(ei.suffix(q_start).suffix((inv_start+k) as nat)));
                    assert(q1.satisfied_by(eij.suffix(k)));
                    assert(q1.and(inv).satisfied_by(eij.suffix(k)));
                    assert(q1.and(inv).implies(q2).satisfied_by(eij.suffix(k)));
                }
                eventually_proved_by_witness(ei, always(q2), j);
            }
        }
    }
}


}
