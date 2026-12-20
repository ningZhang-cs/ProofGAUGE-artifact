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

}


pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}


// File: rules.rs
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

#[verifier::external_body]
proof fn eventually_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires eventually(p).satisfied_by(ex),
    ensures exists |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

proof fn eventually_propagate_backwards<T>(ex: Execution<T>, p: TempPred<T>, i: nat, earlier: nat)
    requires eventually(p).satisfied_by(ex.suffix(i)), earlier <= i,
    ensures eventually(p).satisfied_by(ex), eventually(p).satisfied_by(ex.suffix(earlier)),
{
    eventually_unfold(ex.suffix(i), p);
    let j = eventually_choose_witness(ex.suffix(i), p);
    assert(p.satisfied_by(ex.suffix(i).suffix(j)));
    assert forall |k: nat| #[trigger] (ex.suffix(i).suffix(j).nat_to_state)(k)
        == (ex.suffix(i + j).nat_to_state)(k) by {
    }
    execution_equality(ex.suffix(i).suffix(j), ex.suffix(i + j));
    assert(p.satisfied_by(ex.suffix(i + j)));
    assert(exists |n: nat| p.satisfied_by(#[trigger] ex.suffix(n)));
    let offset = (i + j - earlier) as nat;
    assert forall |k: nat| #[trigger] (ex.suffix(earlier).suffix(offset).nat_to_state)(k)
        == (ex.suffix(i + j).nat_to_state)(k) by {
    }
    execution_equality(ex.suffix(earlier).suffix(offset), ex.suffix(i + j));
    assert(p.satisfied_by(ex.suffix(earlier).suffix(offset)));
    assert(exists |n: nat| p.satisfied_by(#[trigger] ex.suffix(earlier).suffix(n)));
}

}
