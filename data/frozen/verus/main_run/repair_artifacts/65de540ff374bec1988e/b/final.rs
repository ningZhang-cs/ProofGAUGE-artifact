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
        TempPred::new(|ex: Execution<T>| forall |i: nat| self.satisfied_by(#[trigger] ex.suffix(i)) ==>
            exists |j: nat| j > 0 && other.satisfied_by(ex.suffix(i).suffix(j)))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.satisfied_by(ex) &&
        forall |i: nat| i > 0 ==> #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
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
    ensures forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)) ==>
        exists |j: nat| j > 0 && q.satisfied_by(ex.suffix(i).suffix(j)),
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
        spec.entails(always(inv)),
        spec.entails(p.leads_to(always(q1))),
        q1.and(inv).entails(q2),
    ensures spec.entails(p.leads_to(always(q2))),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies p.leads_to(always(q2)).satisfied_by(ex) by {
        assert(spec.implies(always(inv)).satisfied_by(ex));
        implies_apply(ex, spec, always(inv));
        assert(spec.implies(p.leads_to(always(q1))).satisfied_by(ex));
        implies_apply(ex, spec, p.leads_to(always(q1)));
        assert(always(inv).satisfied_by(ex));
        assert(p.leads_to(always(q1)).satisfied_by(ex));
        leads_to_unfold(ex, p, always(q1));
        assert forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)) implies
            exists |j: nat| j > 0 && always(q2).satisfied_by(ex.suffix(i).suffix(j)) by {
            let start = ex.suffix(i);
                let j = choose |j: nat| j > 0 && always(q1).satisfied_by(start.suffix(j));
                let middle = start.suffix(j);
                assert(always(q1).satisfied_by(middle));
                assert forall |k: nat| q2.satisfied_by(#[trigger] middle.suffix(k)) by {
                    let end = middle.suffix(k);
                    let absolute = ex.suffix((i + j + k) as nat);
                    assert forall |n: nat| #[trigger] (end.nat_to_state)(n) == (absolute.nat_to_state)(n) by {
                    }
                    execution_equality(end, absolute);
                    if k == 0 {
                        assert forall |n: nat| #[trigger] (end.nat_to_state)(n) == (middle.nat_to_state)(n) by {
                        }
                        execution_equality(end, middle);
                    }
                    assert(q1.satisfied_by(end));
                    assert(inv.satisfied_by(absolute));
                    assert(q1.and(inv).satisfied_by(end));
                    assert(q1.and(inv).implies(q2).satisfied_by(end));
                    implies_apply(end, q1.and(inv), q2);
                    assert(q2.satisfied_by(end));
                }
                assert forall |n: nat| #[trigger] (middle.suffix(0).nat_to_state)(n) == (middle.nat_to_state)(n) by {
                }
                execution_equality(middle.suffix(0), middle);
                assert(always(q2).satisfied_by(middle));
                assert(exists |j: nat| j > 0 && always(q2).satisfied_by(ex.suffix(i).suffix(j)));
        }
    }
}


}
