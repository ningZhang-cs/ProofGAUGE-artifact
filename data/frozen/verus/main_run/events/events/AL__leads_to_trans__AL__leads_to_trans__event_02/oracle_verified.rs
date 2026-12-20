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



// Runtime composition of two finite progress budgets. Overflow is reported
// rather than silently wrapping a deadline.
pub fn compose_budgets(first: u64, second: u64) -> (result: Option<u64>)
    ensures
        match result {
            Some(n) => n as nat == combined_budget(first, second),
            None => combined_budget(first, second) > u64::MAX as nat,
        },
        combined_budget(first, second) <= u64::MAX as nat ==> result.is_some(),
{
    if first <= u64::MAX - second {
        Some(first + second)
    } else {
        None
    }
}

pub open spec fn combined_budget(first: u64, second: u64) -> nat {
    (first as nat + second as nat) as nat
}

pub open spec fn bounded_leads_to<T>(p: TempPred<T>, q: TempPred<T>, limit: nat) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) ==>
        exists |j: nat| j <= limit && q.satisfied_by(#[trigger] ex.suffix(i).suffix(j)))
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
proof fn eventually_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires eventually(p).satisfied_by(ex),
    ensures exists |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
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
proof fn entails_apply<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn eventually_propagate_backwards<T>(ex: Execution<T>, p: TempPred<T>, i: nat)
    requires eventually(p).satisfied_by(ex.suffix(i)),
    ensures eventually(p).satisfied_by(ex),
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

pub proof fn leads_to_trans<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>, first: u64, second: u64)
    requires
        spec.entails(bounded_leads_to(p, q, first as nat)),
        spec.entails(bounded_leads_to(q, r, second as nat)),
        combined_budget(first, second) <= u64::MAX as nat,
    ensures
        spec.entails(bounded_leads_to(p, r, combined_budget(first, second))),
        spec.entails(p.leads_to(r)),
{

    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies bounded_leads_to(p, r, combined_budget(first, second)).satisfied_by(ex) by {
        entails_apply(ex, spec, bounded_leads_to(p, q, first as nat));
        entails_apply(ex, spec, bounded_leads_to(q, r, second as nat));
        assert forall |i: nat| p.satisfied_by(ex.suffix(i)) implies exists |n: nat| n <= combined_budget(first, second) && r.satisfied_by(#[trigger] ex.suffix(i).suffix(n)) by {
            let ei = ex.suffix(i);
            let j = choose |j: nat| j <= first as nat && q.satisfied_by(#[trigger] ei.suffix(j));
            let eij = ei.suffix(j);
            assert(eij == ex.suffix(i + j)) by { execution_equality(eij, ex.suffix(i + j)); }
            let k = choose |k: nat| k <= second as nat && r.satisfied_by(#[trigger] eij.suffix(k));
            assert(eij.suffix(k) == ei.suffix(j + k)) by { execution_equality(eij.suffix(k), ei.suffix(j + k)); }
            assert(j + k <= combined_budget(first, second));
        }
    }
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies p.leads_to(r).satisfied_by(ex) by {
        entails_apply(ex, spec, bounded_leads_to(p, r, combined_budget(first, second)));
        assert forall |i: nat| p.implies(eventually(r)).satisfied_by(ex.suffix(i)) by {
            let ei = ex.suffix(i);
            if p.satisfied_by(ei) {
                let j = choose |j: nat| j <= combined_budget(first, second) && r.satisfied_by(#[trigger] ei.suffix(j));
                assert(eventually(r).satisfied_by(ei));
            }
        }
    }
}


}
