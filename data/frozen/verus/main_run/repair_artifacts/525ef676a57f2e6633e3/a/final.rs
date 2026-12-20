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

pub open spec fn exclusive_choice(a: bool, b: bool) -> bool {
    a != b
}

pub fn evaluate_exclusive_choice(a: bool, b: bool) -> (result: bool)
    ensures result == exclusive_choice(a, b),
{
    a != b
}

pub open spec fn exclusive<T>(p: TempPred<T>, q: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exclusive_choice(p.satisfied_by(ex), q.satisfied_by(ex)))
}

pub proof fn or_leads_to_combine<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        spec.entails(p.leads_to(r)),
        spec.entails(q.leads_to(r)),
    ensures
        spec.entails(p.or(q).leads_to(r)),
        spec.entails(exclusive(p, q).leads_to(r)),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies p.or(q).leads_to(r).satisfied_by(ex) by {
        assert(spec.implies(p.leads_to(r)).satisfied_by(ex));
        assert(spec.implies(q.leads_to(r)).satisfied_by(ex));
        assert(p.leads_to(r).satisfied_by(ex));
        assert(q.leads_to(r).satisfied_by(ex));
        leads_to_unfold(ex, p, r);
        leads_to_unfold(ex, q, r);
        assert forall |i: nat| p.or(q).implies(eventually(r)).satisfied_by(#[trigger] ex.suffix(i)) by {
            let suffix = ex.suffix(i);
            if p.or(q).satisfied_by(suffix) {
                if p.satisfied_by(suffix) {
                    implies_apply(suffix, p, eventually(r));
                } else {
                    assert(q.satisfied_by(suffix));
                    implies_apply(suffix, q, eventually(r));
                }
            }
        }
    }
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies exclusive(p, q).leads_to(r).satisfied_by(ex) by {
        assert(p.or(q).leads_to(r).satisfied_by(ex));
        leads_to_unfold(ex, p.or(q), r);
        assert forall |i: nat| exclusive(p, q).implies(eventually(r)).satisfied_by(#[trigger] ex.suffix(i)) by {
            let suffix = ex.suffix(i);
            if exclusive(p, q).satisfied_by(suffix) {
                assert(p.or(q).satisfied_by(suffix));
                implies_apply(suffix, p.or(q), eventually(r));
            }
        }
    }
}


}
