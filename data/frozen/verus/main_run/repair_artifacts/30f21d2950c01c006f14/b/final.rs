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


pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn implies_apply<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
	{
		unimplemented!()
	}

// The runtime monitor reports whether both links of an implication chain hold.
pub open spec fn chain_holds(p: bool, q: bool, r: bool) -> bool {
    (p ==> q) && (q ==> r)
}

pub fn check_chain(p: bool, q: bool, r: bool) -> (ok: bool)
    ensures ok == chain_holds(p, q, r),
{
    if p && !q {
        false
    } else {
        !q || r
    }
}

pub proof fn entails_trans<T>(p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        p.entails(q),
        q.entails(r),
    ensures
        p.entails(r),
        forall |ex: Execution<T>| chain_holds(p.satisfied_by(ex), q.satisfied_by(ex), r.satisfied_by(ex)),
{
    assert forall |ex: Execution<T>| chain_holds(p.satisfied_by(ex), q.satisfied_by(ex), r.satisfied_by(ex)) by {
        assert(p.implies(q).satisfied_by(ex));
        assert(q.implies(r).satisfied_by(ex));
    }
    assert forall |ex: Execution<T>| p.implies(r).satisfied_by(ex) by {
        if p.satisfied_by(ex) {
            assert(p.implies(q).satisfied_by(ex));
            implies_apply(ex, p, q);
            assert(q.implies(r).satisfied_by(ex));
            implies_apply(ex, q, r);
        }
    }
}


}
