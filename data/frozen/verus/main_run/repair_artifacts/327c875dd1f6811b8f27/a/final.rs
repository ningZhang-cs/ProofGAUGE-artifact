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

pub open spec fn stable<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.implies(always(temp_pred)).satisfied_by(ex))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn stable_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires stable(p).satisfied_by(ex),
    ensures p.satisfied_by(ex) ==> forall |i| p.satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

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
pub proof fn execution_equality<T>(ex1: Execution<T>, ex2: Execution<T>)
    requires forall |i: nat| #[trigger] (ex1.nat_to_state)(i) == (ex2.nat_to_state)(i),
    ensures ex1 == ex2,
	{
		unimplemented!()
	}

// Evaluate the two independently supplied runtime gates as one condition.
pub open spec fn condition_pair(a: bool, b: bool) -> bool { a && b }

pub fn conditions_hold(a: bool, b: bool) -> (enabled: bool)
    ensures enabled == condition_pair(a, b),
{
    a && b
}

pub open spec fn combined_conditions<T>(c: TempPred<T>, d: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| condition_pair(c.satisfied_by(ex), d.satisfied_by(ex)))
}

pub proof fn unpack_conditions_from_spec<T>(spec: TempPred<T>, c: TempPred<T>, d: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        valid(stable(spec)),
        spec.and(combined_conditions(c, d)).entails(p.leads_to(q)),
    ensures spec.entails(p.and(combined_conditions(c, d)).leads_to(q)),
{
    assert forall |ex: Execution<T>| #[trigger] spec.implies(p.and(combined_conditions(c, d)).leads_to(q)).satisfied_by(ex) by {
        if spec.satisfied_by(ex) {
            stable_unfold(ex, spec);
            assert forall |i: nat| #[trigger] p.and(combined_conditions(c, d)).implies(eventually(q)).satisfied_by(ex.suffix(i)) by {
                let s = ex.suffix(i);
                if p.and(combined_conditions(c, d)).satisfied_by(s) {
                    assert(spec.satisfied_by(s));
                    assert(spec.and(combined_conditions(c, d)).satisfied_by(s));
                    assert(spec.and(combined_conditions(c, d)).implies(p.leads_to(q)).satisfied_by(s));
                    implies_apply(s, spec.and(combined_conditions(c, d)), p.leads_to(q));
                    assert(p.leads_to(q).satisfied_by(s));
                    leads_to_unfold(s, p, q);
                    assert(p.implies(eventually(q)).satisfied_by(s.suffix(0)));
                    assert forall |j: nat| #[trigger] (s.nat_to_state)(j) == (s.suffix(0).nat_to_state)(j) by { }
                    execution_equality(s, s.suffix(0));
                    assert(eventually(q).satisfied_by(s));
                }
            }
        }
    }
}


}
