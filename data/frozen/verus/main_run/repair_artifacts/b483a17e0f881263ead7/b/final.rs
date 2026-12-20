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

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


// The temporal operator starts with the next state.
pub open spec fn next_index(i: nat) -> nat {
    i + 1
}

pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(next_index(i))))
}


// A finite trace is extended with true after its end.
pub open spec fn trace_execution(trace: Seq<bool>) -> Execution<bool> {
    Execution { nat_to_state: |i: nat| if i < trace.len() { trace[i as int] } else { true } }
}

pub open spec fn current_is_true() -> TempPred<bool> {
    TempPred::new(|ex: Execution<bool>| (ex.nat_to_state)(0))
}

pub fn future_all(trace: &Vec<bool>) -> (result: bool)
    ensures result == always(current_is_true()).satisfied_by(trace_execution(trace@)),
{
    let mut i: usize = if trace.len() == 0 { 0 } else { 1 };
    let mut result = true;
    while i < trace.len()
        invariant
            i <= trace.len(),
            trace.len() > 0 ==> i >= 1,
            result == (forall |j: int| 1 <= j < i ==> #[trigger] trace@[j]),
        decreases trace.len() - i,
    {
        result = result && trace[i];
        i = i + 1;
    }
    proof {
        let ex = trace_execution(trace@);
        if result {
            assert forall |j: nat| #[trigger] current_is_true().satisfied_by(ex.suffix(next_index(j))) by {
                if next_index(j) < trace@.len() {
                    assert(trace@[(next_index(j)) as int]);
                }
            }
        } else {
            assert(!forall |j: int| 1 <= j < i ==> #[trigger] trace@[j]);
            let j = choose |j: int| 1 <= j < i && !trace@[j];
            let k = (j - 1) as nat;
            assert(!current_is_true().satisfied_by(ex.suffix(next_index(k))));
        }
    }
    result
}

pub open spec fn after_one<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.satisfied_by(ex.suffix(1)))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
pub proof fn execution_equality<T>(ex1: Execution<T>, ex2: Execution<T>)
    requires forall |i: nat| #[trigger] (ex1.nat_to_state)(i) == (ex2.nat_to_state)(i),
    ensures ex1 == ex2,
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

proof fn always_double_equality<T>(p: TempPred<T>)
    ensures always(always(p)) == after_one(always(p)),
{
    assert forall |ex: Execution<T>| always(always(p)).satisfied_by(ex) implies after_one(always(p)).satisfied_by(ex) by {
        assert(always(p).satisfied_by(ex.suffix(next_index(0))));
    }
    assert forall |ex: Execution<T>| after_one(always(p)).satisfied_by(ex) implies always(always(p)).satisfied_by(ex) by {
        assert forall |i: nat| #[trigger] always(p).satisfied_by(ex.suffix(next_index(i))) by {
            assert forall |j: nat| #[trigger] p.satisfied_by(ex.suffix(next_index(i)).suffix(next_index(j))) by {
                let n = (i + j) as nat;
                assert(p.satisfied_by(ex.suffix(1).suffix(next_index(n))));
                assert forall |k: nat| #[trigger] (ex.suffix(next_index(i)).suffix(next_index(j)).nat_to_state)(k) == (ex.suffix(1).suffix(next_index(n)).nat_to_state)(k) by {};
                execution_equality(ex.suffix(next_index(i)).suffix(next_index(j)), ex.suffix(1).suffix(next_index(n)));
            }
        }
    }
    temp_pred_equality(always(always(p)), after_one(always(p)));
}


}
