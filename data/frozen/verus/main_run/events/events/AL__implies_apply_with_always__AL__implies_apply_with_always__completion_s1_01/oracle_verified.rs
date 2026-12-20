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

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}


// File: rules.rs
	#[verifier::external_body]
proof fn always_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

proof fn implies_apply_with_always<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>, start: nat)
    requires
        always(p.implies(q)).satisfied_by(ex),
        always(p).satisfied_by(ex),
    ensures always(q).satisfied_by(ex.suffix(start)),
{
    always_unfold(ex, p.implies(q));
    always_unfold(ex, p);
    assert forall |i: nat| q.satisfied_by(#[trigger] ex.suffix(start).suffix(i)) by {
        assert(ex.suffix(start).suffix(i).nat_to_state =~= ex.suffix((start + i) as nat).nat_to_state);
        assert(ex.suffix(start).suffix(i) =~= ex.suffix((start + i) as nat));
        assert(p.implies(q).satisfied_by(ex.suffix((start + i) as nat)));
        assert(p.satisfied_by(ex.suffix((start + i) as nat)));
    }
}

// Advance a trace cursor only when its machine-sized position does not overflow.
// The temporal guarantee follows the returned cursor.
fn advance_and_apply_with_always<T>(
    pos: usize, step: usize, Ghost(ex): Ghost<Execution<T>>,
    Ghost(p): Ghost<TempPred<T>>, Ghost(q): Ghost<TempPred<T>>,
) -> (result: Option<usize>)
    requires
        always(p.implies(q)).satisfied_by(ex),
        always(p).satisfied_by(ex),
    ensures
        match result {
            Some(next) => next as nat == pos as nat + step as nat
                && always(q).satisfied_by(ex.suffix(next as nat)),
            None => pos as nat + step as nat > usize::MAX as nat,
        },
{
    match pos.checked_add(step) {
        Some(next) => {
            proof { implies_apply_with_always(ex, p, q, next as nat); }
            Some(next)
        },
        None => None,
    }
}


}
