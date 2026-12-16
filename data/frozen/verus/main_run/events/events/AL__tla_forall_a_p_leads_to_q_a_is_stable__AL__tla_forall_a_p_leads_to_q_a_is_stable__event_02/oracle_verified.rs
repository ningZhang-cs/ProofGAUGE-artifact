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

pub open spec fn tla_forall<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn stable<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.implies(always(temp_pred)).satisfied_by(ex))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// A cursor advances to the end rather than wrapping or passing it.
pub open spec fn capped_advance(pos: nat, step: nat, end: nat) -> nat {
    if pos + step <= end { (pos + step) as nat } else { end }
}

pub fn advance_cursor(pos: u64, step: u64, end: u64) -> (next: u64)
    requires pos <= end,
    ensures next as nat == capped_advance(pos as nat, step as nat, end as nat),
{
    if step <= end - pos { pos + step } else { end }
}

pub open spec fn stable_through<T>(pred: TempPred<T>, end: nat) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| pred.satisfied_by(ex) ==>
        forall |i: nat| #[trigger] pred.satisfied_by(ex.suffix(capped_advance(0, i, end))))
}

// File: rules.rs
pub proof fn tla_forall_a_p_leads_to_q_a_is_stable<T, A>(p: TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>, end: nat)
    requires forall |a: A| #[trigger] valid(stable_through(p.leads_to(a_to_q(a)), end)),
    ensures valid(stable_through(tla_forall(|a: A| p.leads_to(a_to_q(a))), end)),
{
    let all = tla_forall(|a: A| p.leads_to(a_to_q(a)));
    assert forall |ex: Execution<T>| #[trigger] stable_through(all, end).satisfied_by(ex) by {
        if all.satisfied_by(ex) {
            assert forall |i: nat| #[trigger] all.satisfied_by(ex.suffix(capped_advance(0, i, end))) by {
                assert forall |a: A| #[trigger] p.leads_to(a_to_q(a)).satisfied_by(ex.suffix(capped_advance(0, i, end))) by {
                    assert(valid(stable_through(p.leads_to(a_to_q(a)), end)));
                    assert(stable_through(p.leads_to(a_to_q(a)), end).satisfied_by(ex));
                    assert((|a: A| p.leads_to(a_to_q(a)))(a).satisfied_by(ex));
                    assert(p.leads_to(a_to_q(a)).satisfied_by(ex));
                }
            }
        }
    }
}

}
