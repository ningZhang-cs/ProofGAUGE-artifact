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

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

#[verifier(reject_recursive_types(T))]
#[verifier(reject_recursive_types(A))]
pub struct PredFamily<T, A> {
    pub domain: Set<A>,
    pub members: spec_fn(A) -> TempPred<T>,
}

pub open spec fn tla_forall<T, A>(family: PredFamily<T, A>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] family.domain.contains(a) ==> (family.members)(a).satisfied_by(ex))
}

pub open spec fn stable<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.implies(always(temp_pred)).satisfied_by(ex))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
pub proof fn tla_forall_a_p_leads_to_q_a_is_stable<T, A>(p: TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>, domain: Set<A>)
    requires forall |a: A| #[trigger] domain.contains(a) ==> valid(stable(p.leads_to(a_to_q(a)))),
    ensures valid(stable(tla_forall(PredFamily { domain, members: |a: A| p.leads_to(a_to_q(a)) }))),
{
    let family = PredFamily { domain, members: |a: A| p.leads_to(a_to_q(a)) };
    let all = tla_forall(family);
    assert forall |ex: Execution<T>| #[trigger] stable(all).satisfied_by(ex) by {
        if all.satisfied_by(ex) {
            assert forall |i: nat| #[trigger] all.satisfied_by(ex.suffix(i)) by {
                assert forall |a: A| #[trigger] domain.contains(a) ==> p.leads_to(a_to_q(a)).satisfied_by(ex.suffix(i)) by {
                    if domain.contains(a) {
                        assert(valid(stable(p.leads_to(a_to_q(a)))));
                        assert(stable(p.leads_to(a_to_q(a))).satisfied_by(ex));
                        assert((family.members)(a).satisfied_by(ex));
                        assert(p.leads_to(a_to_q(a)).satisfied_by(ex));
                    }
                }
            }
        }
    }
}

}
