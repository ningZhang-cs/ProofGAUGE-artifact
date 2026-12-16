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

    pub open spec fn and(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) && other.satisfied_by(ex))
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn leads_to(self, other: Self) -> Self {
        always(self.implies(eventually(other)))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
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

	#[verifier::external_body]
proof fn always_propagate_forwards<T>(ex: Execution<T>, p: TempPred<T>, i: nat)
    requires always(p).satisfied_by(ex),
    ensures always(p).satisfied_by(ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn eventually_proved_by_witness<T>(ex: Execution<T>, p: TempPred<T>, witness_idx: nat)
    requires p.satisfied_by(ex.suffix(witness_idx)),
    ensures eventually(p).satisfied_by(ex)
	{
		unimplemented!()
	}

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
pub proof fn always_and_equality<T>(p: TempPred<T>, q: TempPred<T>)
    ensures always(p.and(q)) == always(p).and(always(q)),
	{
		unimplemented!()
	}

pub proof fn leads_to_always_combine<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>, s: TempPred<T>)
    requires
        spec.entails(p.leads_to(always(q))),
        spec.entails(p.leads_to(always(r))),
        spec.entails(p.leads_to(always(s))),
    ensures
        spec.entails(p.leads_to(always(q.and(r)))),
        spec.entails(p.leads_to(always(q).and(always(r)))),
        spec.entails(p.leads_to(always(q.and(r).and(s)))),
{
    always_and_equality(q, r);
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
        p.leads_to(always(q).and(always(r))).satisfied_by(ex) by {
        assert(spec.implies(p.leads_to(always(q))).satisfied_by(ex));
        assert(spec.implies(p.leads_to(always(r))).satisfied_by(ex));
        implies_apply(ex, spec, p.leads_to(always(q)));
        implies_apply(ex, spec, p.leads_to(always(r)));
        assert forall |i: nat| p.implies(eventually(always(q).and(always(r))))
            .satisfied_by(ex.suffix(i)) by {
            let s = ex.suffix(i);
            if p.satisfied_by(s) {
                assert(p.implies(eventually(always(q))).satisfied_by(s));
                assert(p.implies(eventually(always(r))).satisfied_by(s));
                implies_apply(s, p, eventually(always(q)));
                implies_apply(s, p, eventually(always(r)));
                let a = eventually_choose_witness(s, always(q));
                let b = eventually_choose_witness(s, always(r));
                assert(always(q).satisfied_by(s.suffix(a)));
                assert(always(r).satisfied_by(s.suffix(b)));
                always_propagate_forwards(s.suffix(a), q, b);
                always_propagate_forwards(s.suffix(b), r, a);
                assert forall |j: nat| #[trigger] (s.suffix(a).suffix(b).nat_to_state)(j)
                    == (s.suffix(a + b).nat_to_state)(j) by {};
                execution_equality(s.suffix(a).suffix(b), s.suffix(a + b));
                assert forall |j: nat| #[trigger] (s.suffix(b).suffix(a).nat_to_state)(j)
                    == (s.suffix(a + b).nat_to_state)(j) by {};
                execution_equality(s.suffix(b).suffix(a), s.suffix(a + b));
                assert(always(q).and(always(r)).satisfied_by(s.suffix(a + b)));
                eventually_proved_by_witness(s, always(q).and(always(r)), a + b);
            }
        }
    }
    assert(spec.entails(p.leads_to(always(q).and(always(r)))));
    always_and_equality(q.and(r), s);
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
        p.leads_to(always(q.and(r)).and(always(s))).satisfied_by(ex) by {
        implies_apply(ex, spec, p.leads_to(always(q.and(r))));
        implies_apply(ex, spec, p.leads_to(always(s)));
        assert forall |i: nat| p.implies(eventually(always(q.and(r)).and(always(s))))
            .satisfied_by(ex.suffix(i)) by {
            let suffix = ex.suffix(i);
            if p.satisfied_by(suffix) {
                implies_apply(suffix, p, eventually(always(q.and(r))));
                implies_apply(suffix, p, eventually(always(s)));
                let a = eventually_choose_witness(suffix, always(q.and(r)));
                let b = eventually_choose_witness(suffix, always(s));
                always_propagate_forwards(suffix.suffix(a), q.and(r), b);
                always_propagate_forwards(suffix.suffix(b), s, a);
                assert forall |j: nat| #[trigger] (suffix.suffix(a).suffix(b).nat_to_state)(j)
                    == (suffix.suffix(a + b).nat_to_state)(j) by {};
                execution_equality(suffix.suffix(a).suffix(b), suffix.suffix(a + b));
                assert forall |j: nat| #[trigger] (suffix.suffix(b).suffix(a).nat_to_state)(j)
                    == (suffix.suffix(a + b).nat_to_state)(j) by {};
                execution_equality(suffix.suffix(b).suffix(a), suffix.suffix(a + b));
                eventually_proved_by_witness(suffix, always(q.and(r)).and(always(s)), a + b);
            }
        }
    }
}

}
