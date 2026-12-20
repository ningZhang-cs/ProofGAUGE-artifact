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

    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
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
pub proof fn temp_pred_equality<T>(p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        q.entails(p),
    ensures p == q,
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn a_to_temp_pred_equality<T, A>(p: spec_fn(A) -> TempPred<T>, q: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| #[trigger] p(a).entails(q(a)) && q(a).entails(p(a)),
    ensures p == q,
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn tla_forall_not_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>)
    ensures tla_forall(|a: A| not(a_to_p(a))) == not(tla_exists(a_to_p)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn tla_forall_or_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_forall(|a: A| a_to_p(a).or(q)) == tla_forall(a_to_p).or(q),
	{
		unimplemented!()
	}

pub open spec fn seq_forall<T>(ps: Seq<TempPred<T>>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: int| 0 <= i < ps.len() ==> #[trigger] ps[i].satisfied_by(ex))
}

pub open spec fn seq_exists<T>(ps: Seq<TempPred<T>>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: int| 0 <= i < ps.len() && #[trigger] ps[i].satisfied_by(ex))
}

pub open spec fn seq_implies<T>(ps: Seq<TempPred<T>>, q: TempPred<T>) -> Seq<TempPred<T>> {
    Seq::new(ps.len(), |i: int| ps[i].implies(q))
}

proof fn tla_forall_implies_equality1<T>(ps: Seq<TempPred<T>>, q: TempPred<T>)
    ensures seq_forall(seq_implies(ps, q)) == seq_exists(ps).implies(q),
{
    let mapped = seq_implies(ps, q);
    let lhs = seq_forall(mapped);
    let rhs = seq_exists(ps).implies(q);
    assert forall |ex: Execution<T>| lhs.satisfied_by(ex) implies rhs.satisfied_by(ex) by {
        if lhs.satisfied_by(ex) && seq_exists(ps).satisfied_by(ex) {
            let i = choose |i: int| 0 <= i < ps.len() && #[trigger] ps[i].satisfied_by(ex);
            assert(mapped[i] == ps[i].implies(q));
            assert(mapped[i].satisfied_by(ex));
        }
    }
    assert forall |ex: Execution<T>| rhs.satisfied_by(ex) implies lhs.satisfied_by(ex) by {
        if rhs.satisfied_by(ex) {
          assert forall |i: int| 0 <= i < mapped.len() implies #[trigger] mapped[i].satisfied_by(ex) by {
            assert(mapped[i] == ps[i].implies(q));
            if ps[i].satisfied_by(ex) {
                assert(seq_exists(ps).satisfied_by(ex));
            }
          }
        }
    }
    temp_pred_equality(lhs, rhs);
}


}
