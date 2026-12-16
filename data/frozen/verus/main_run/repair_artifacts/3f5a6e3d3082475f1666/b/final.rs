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

pub proof fn or_leads_to_combine<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>, s: TempPred<T>)
    requires
        spec.entails(p.leads_to(r)),
        spec.entails(q.leads_to(s)),
    ensures spec.entails(p.or(q).leads_to(r.or(s))),
{
    assert forall |ex: Execution<T>| spec.implies(p.or(q).leads_to(r.or(s))).satisfied_by(ex) by {
        if spec.satisfied_by(ex) {
            assert(spec.implies(p.leads_to(r)).satisfied_by(ex));
            assert(spec.implies(q.leads_to(s)).satisfied_by(ex));
            implies_apply(ex, spec, p.leads_to(r));
            implies_apply(ex, spec, q.leads_to(s));
            leads_to_unfold(ex, p, r);
            leads_to_unfold(ex, q, s);
            assert forall |i: nat| p.or(q).implies(eventually(r.or(s))).satisfied_by(#[trigger] ex.suffix(i)) by {
                if p.or(q).satisfied_by(ex.suffix(i)) {
                    if p.satisfied_by(ex.suffix(i)) {
                        implies_apply(ex.suffix(i), p, eventually(r));
                        let j = choose |j: nat| r.satisfied_by(ex.suffix(i).suffix(j));
                        assert(r.or(s).satisfied_by(ex.suffix(i).suffix(j)));
                    } else {
                        assert(q.satisfied_by(ex.suffix(i)));
                        implies_apply(ex.suffix(i), q, eventually(s));
                        let j = choose |j: nat| s.satisfied_by(ex.suffix(i).suffix(j));
                        assert(r.or(s).satisfied_by(ex.suffix(i).suffix(j)));
                    }
                }
            }
        }
    }
}


}
