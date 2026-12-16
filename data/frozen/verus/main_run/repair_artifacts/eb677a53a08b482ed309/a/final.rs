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

    pub open spec fn satisfied_by(self, execution: Execution<T>) -> bool {
        (self.pred)(execution)
    }

}



// File: rules.rs
#[verifier::external_body]
pub proof fn execution_equality<T>(ex1: Execution<T>, ex2: Execution<T>)
    requires forall |i: nat| #[trigger] (ex1.nat_to_state)(i) == (ex2.nat_to_state)(i),
    ensures ex1 == ex2,
	{
		unimplemented!()
	}


proof fn always_p_or_eventually_q_proof<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat)
    requires
        forall |idx| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
        forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)),
        forall |idx| !q.satisfied_by(#[trigger] ex.suffix(idx)),
        p.satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(i)),
{
    always_p_induction(ex, next, p, q, i);
}

proof fn always_p_induction<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat)
    requires
        forall |idx| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
        forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)),
        forall |idx| !q.satisfied_by(#[trigger] ex.suffix(idx)),
        p.satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(i)),
    decreases i,
{
    if i == 0 {
        assert forall |k: nat| #[trigger] (ex.suffix(0).nat_to_state)(k) == (ex.nat_to_state)(k) by {
        }
        execution_equality(ex.suffix(0), ex);
    } else {
        let j = (i - 1) as nat;
        always_p_induction(ex, next, p, q, j);
        assert(next.satisfied_by(ex.suffix(j)));
        assert(!q.satisfied_by(ex.suffix(i)));
    }
}


fn always_p_or_eventually_q_rec<T>(ex: Ghost<Execution<T>>, next: Ghost<TempPred<T>>, p: Ghost<TempPred<T>>, q: Ghost<TempPred<T>>, i: u64) -> (result: u64)
    requires
        i < u64::MAX,
        forall |idx| p@.satisfied_by(ex@.suffix(idx)) && next@.satisfied_by(ex@.suffix(idx)) ==> p@.satisfied_by(ex@.suffix(idx + 1)) || q@.satisfied_by(ex@.suffix(idx + 1)),
        forall |idx| next@.satisfied_by(#[trigger] ex@.suffix(idx)),
        forall |idx| !q@.satisfied_by(#[trigger] ex@.suffix(idx)),
        p@.satisfied_by(ex@),
    ensures
        result == i + 1,
        p@.satisfied_by(ex@.suffix(result as nat)),
{
    proof {
        always_p_or_eventually_q_proof(ex@, next@, p@, q@, (i + 1) as nat);
    }
    i + 1
}

}
