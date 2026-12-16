use vstd::prelude::*;

fn main() {}

verus!{

pub type StatePred<T> = spec_fn(T) -> bool;

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn head(self) -> T {
        (self.nat_to_state)(0)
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


pub open spec fn lift_state<T>(state_pred: StatePred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| state_pred(ex.head()))
}

pub open spec fn tla_exists<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
pub proof fn temp_pred_equality<T>(p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        q.entails(p),
    ensures p == q,
	{
		unimplemented!()
	}

proof fn tla_exists_equality<T, A>(f: spec_fn(A, T) -> bool, witness: A)
    ensures
        lift_state(|t| exists |a| #[trigger] f(a, t)) == tla_exists(|a| lift_state(|t| f(a, t))),
        lift_state(|t| f(witness, t)).entails(tla_exists(|a| lift_state(|t| f(a, t)))),
{
    let p = lift_state(|t| exists |a| #[trigger] f(a, t));
    let g = |a: A| lift_state(|t| f(a, t));
    let q = tla_exists(g);
    assert(p.entails(q)) by {
        assert forall |ex: Execution<T>| p.satisfied_by(ex) implies q.satisfied_by(ex) by {
            let a = choose |a: A| #[trigger] f(a, ex.head());
            assert(g(a).satisfied_by(ex));
        }
    }
    assert(q.entails(p)) by {
        assert forall |ex: Execution<T>| q.satisfied_by(ex) implies p.satisfied_by(ex) by {
            let a = choose |a: A| #[trigger] g(a).satisfied_by(ex);
            assert(f(a, ex.head()));
        }
    }
    temp_pred_equality(p, q);
    assert(lift_state(|t| f(witness, t)).entails(q)) by {
        assert forall |ex: Execution<T>| lift_state(|t| f(witness, t)).satisfied_by(ex) implies q.satisfied_by(ex) by {
            assert(g(witness).satisfied_by(ex));
        }
    }
}
// Return the first index whose state predicate holds.
pub fn first_true(values: &Vec<bool>) -> (result: Option<usize>)
    ensures
        result.is_some() == tla_exists(|i: nat| lift_state(|s: Seq<bool>| i < s.len() && s[i as int])).satisfied_by(
            Execution { nat_to_state: |n: nat| values@ }),
        result.is_some() ==> result.unwrap() < values.len() && values@[result.unwrap() as int],
        result.is_some() ==> forall |j: int| 0 <= j < result.unwrap() ==> !values@[j],
{
    let mut i: usize = 0;
    while i < values.len()
        invariant
            i <= values.len(),
            forall |j: int| 0 <= j < i ==> !values@[j],
        decreases values.len() - i,
    {
        if values[i] {
            proof {
                tla_exists_equality(|j: nat, s: Seq<bool>| j < s.len() && s[j as int], i as nat);
                let ex = Execution { nat_to_state: |n: nat| values@ };
                let g = |j: nat| lift_state(|s: Seq<bool>| j < s.len() && s[j as int]);
                assert(g(i as nat).satisfied_by(ex));
                assert(tla_exists(g).satisfied_by(ex));
            }
            return Some(i);
        }
        i = i + 1;
    }
    proof {
        tla_exists_equality(|j: nat, s: Seq<bool>| j < s.len() && s[j as int], 0nat);
    }
    None
}



}
