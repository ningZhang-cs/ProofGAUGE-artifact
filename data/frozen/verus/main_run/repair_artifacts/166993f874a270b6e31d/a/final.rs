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


pub open spec fn not<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| !temp_pred.satisfied_by(ex))
}

pub open spec fn tla_forall<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn tla_exists<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn tla_forall_unfold<T, A>(ex: Execution<T>, a_to_p: spec_fn(A) -> TempPred<T>)
    requires tla_forall(a_to_p).satisfied_by(ex),
    ensures forall |a| #[trigger] a_to_p(a).satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn temp_pred_equality<T>(p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        q.entails(p),
    ensures p == q,
	{
		unimplemented!()
	}

proof fn tla_forall_not_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, ex: Execution<T>)
    ensures
        tla_forall(|a: A| not(a_to_p(a))).satisfied_by(ex) == !tla_exists(a_to_p).satisfied_by(ex),
        tla_forall(|a: A| not(a_to_p(a))) == not(tla_exists(a_to_p)),
{
    let f = |a: A| not(a_to_p(a));
    let p = tla_forall(f);
    let q = not(tla_exists(a_to_p));
    assert forall |ex: Execution<T>| p.satisfied_by(ex) implies q.satisfied_by(ex) by {
        tla_forall_unfold(ex, f);
        if tla_exists(a_to_p).satisfied_by(ex) {
            let a = choose |a: A| #[trigger] a_to_p(a).satisfied_by(ex);
            assert(f(a).satisfied_by(ex));
            assert(!a_to_p(a).satisfied_by(ex));
        }
    }
    assert forall |ex: Execution<T>| q.satisfied_by(ex) implies p.satisfied_by(ex) by {
        assert forall |a: A| #[trigger] not(a_to_p(a)).satisfied_by(ex) by {
        }
    }
    temp_pred_equality(p, q);
}
pub open spec fn false_observation(values: Seq<bool>, i: int) -> TempPred<bool> {
    TempPred::new(|_e: Execution<bool>| 0 <= i && i < values.len() && !values[i])
}

// Return whether a finite observation contains a false value.
// Its postcondition uses the temporal quantifier rule for the observation.
fn contains_false(values: &Vec<bool>, Ghost(ex): Ghost<Execution<bool>>) -> (result: bool)
    ensures result == !tla_forall(|i: int| not(false_observation(values@, i))).satisfied_by(ex),
{
    let mut i: usize = 0;
    let mut result = false;
    while i < values.len()
        invariant
            i <= values.len(),
            result == (exists |j: int| 0 <= j && j < i && !values@[j]),
        decreases values.len() - i,
    {
        if !values[i] { result = true; }
        i = i + 1;
    }
    proof {
        let f = |i: int| false_observation(values@, i);
        tla_forall_not_equality(f, ex);
        if result {
            let j = choose |j: int| 0 <= j && j < i && !values@[j];
            assert(f(j).satisfied_by(ex));
            assert(tla_exists(f).satisfied_by(ex));
        }
        if tla_exists(f).satisfied_by(ex) {
            let j = choose |j: int| #[trigger] f(j).satisfied_by(ex);
            assert(0 <= j && j < i && !values@[j]);
            assert(result);
        }
        assert(result == tla_exists(f).satisfied_by(ex));
        assert((|j: int| not(f(j))) =~= (|j: int| not(false_observation(values@, j))));

    }
    result
}

}

