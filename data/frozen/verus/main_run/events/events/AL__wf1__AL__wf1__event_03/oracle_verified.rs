use vstd::prelude::*;

fn main() {}

verus!{

pub type StatePred<T> = spec_fn(T) -> bool;

pub type ActionPred<T> = spec_fn(T, T) -> bool;


// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn head(self) -> T {
        (self.nat_to_state)(0)
    }

    pub open spec fn head_next(self) -> T {
        (self.nat_to_state)(1)
    }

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

    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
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


pub open spec fn lift_state<T>(state_pred: StatePred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| state_pred(ex.head()))
}

pub open spec fn lift_action<T>(action_pred: ActionPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| action_pred(ex.head(), ex.head_next()))
}

pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn later<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.satisfied_by(ex.suffix(1)))
}

pub open spec fn enabled<T>(action_pred: ActionPred<T>) -> StatePred<T> {
    |s: T| exists |s_prime: T| #[trigger] action_pred(s, s_prime)
}

pub open spec fn weak_fairness<T>(action_pred: ActionPred<T>) -> TempPred<T> {
    always(lift_state(enabled(action_pred))).leads_to(lift_action(action_pred))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn weak_fairness_unfold<T>(ex: Execution<T>, p: ActionPred<T>)
    requires weak_fairness(p).satisfied_by(ex),
    ensures forall |i| always(lift_state(enabled(p))).implies(eventually(lift_action(p))).satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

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
proof fn implies_apply_with_always<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.implies(q)).satisfied_by(ex),
        always(p).satisfied_by(ex),
    ensures always(q).satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn execution_equality<T>(ex1: Execution<T>, ex2: Execution<T>)
    requires forall |i: nat| #[trigger] (ex1.nat_to_state)(i) == (ex2.nat_to_state)(i),
    ensures ex1 == ex2,
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn wf1_variant_temp<T>(spec: TempPred<T>, next: TempPred<T>, forward: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        spec.entails(always(p.and(next).implies(later(p).or(later(q))))),
        spec.entails(always(p.and(next).and(forward).implies(later(q)))),
        spec.entails(always(next)),
        spec.entails(always(p).leads_to(forward)),
    ensures spec.entails(p.leads_to(q)),
	{
		unimplemented!()
	}

proof fn wf1_core<T>(spec: TempPred<T>, next: ActionPred<T>, forward: ActionPred<T>, p: StatePred<T>, q: StatePred<T>)
    requires
        forall |s, s_prime: T| p(s) && #[trigger] next(s, s_prime) ==> p(s_prime) || q(s_prime),
        forall |s, s_prime: T| p(s) && #[trigger] next(s, s_prime) && forward(s, s_prime) ==> q(s_prime),
        forall |s: T| #[trigger] p(s) ==> enabled(forward)(s),
        spec.entails(always(lift_action(next))),
        spec.entails(weak_fairness(forward)),
    ensures spec.entails(lift_state(p).leads_to(lift_state(q))),
{
    let lp = lift_state(p);
    let lq = lift_state(q);
    let ln = lift_action(next);
    let lf = lift_action(forward);
    assert(spec.entails(always(lp.and(ln).implies(later(lp).or(later(lq)))))) by {
        assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
            always(lp.and(ln).implies(later(lp).or(later(lq)))).satisfied_by(ex) by {
            assert forall |i: nat| lp.and(ln).implies(later(lp).or(later(lq))).satisfied_by(#[trigger] ex.suffix(i)) by {
                let e = ex.suffix(i);
                assert(e.suffix(1).head() == e.head_next());
            }
        }
    }
    assert(spec.entails(always(lp.and(ln).and(lf).implies(later(lq))))) by {
        assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
            always(lp.and(ln).and(lf).implies(later(lq))).satisfied_by(ex) by {
            assert forall |i: nat| lp.and(ln).and(lf).implies(later(lq)).satisfied_by(#[trigger] ex.suffix(i)) by {
                let e = ex.suffix(i);
                assert(e.suffix(1).head() == e.head_next());
            }
        }
    }
    assert(spec.entails(always(lp).leads_to(lf))) by {
        assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
            always(lp).leads_to(lf).satisfied_by(ex) by {
            implies_apply(ex, spec, weak_fairness(forward));
            assert(weak_fairness(forward).satisfied_by(ex));
            weak_fairness_unfold(ex, forward);
            assert forall |i: nat| always(lp).implies(eventually(lf)).satisfied_by(#[trigger] ex.suffix(i)) by {
                let e = ex.suffix(i);
                if always(lp).satisfied_by(e) {
                    assert(always(lift_state(enabled(forward))).satisfied_by(e)) by {
                        assert forall |j: nat| lift_state(enabled(forward)).satisfied_by(#[trigger] e.suffix(j)) by {
                            assert(lp.satisfied_by(e.suffix(j)));
                        }
                    }
                    implies_apply(e, always(lift_state(enabled(forward))), eventually(lf));
                }
            }
        }
    }
    wf1_variant_temp(spec, ln, lf, lp, lq);
}


pub proof fn wf1<T>(spec: TempPred<T>, next: ActionPred<T>, forward: ActionPred<T>, p: StatePred<T>, q: StatePred<T>)
    requires
        forall |s, s_prime: T| p(s) && !q(s) && #[trigger] next(s, s_prime) ==> p(s_prime) || q(s_prime),
        forall |s, s_prime: T| p(s) && !q(s) && #[trigger] next(s, s_prime) && forward(s, s_prime) ==> q(s_prime),
        forall |s: T| #[trigger] p(s) && !q(s) ==> enabled(forward)(s),
        spec.entails(always(lift_action(next))),
        spec.entails(weak_fairness(forward)),
    ensures spec.entails(lift_state(p).leads_to(lift_state(q))),
{
    let r: StatePred<T> = |s: T| p(s) && !q(s);
    assert forall |s: T, t: T| r(s) && #[trigger] next(s, t) implies r(t) || q(t) by { }
    assert forall |s: T, t: T| r(s) && #[trigger] next(s, t) && forward(s, t) implies q(t) by { }
    assert forall |s: T| #[trigger] r(s) implies enabled(forward)(s) by { }
    wf1_core(spec, next, forward, r, q);
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
        lift_state(p).leads_to(lift_state(q)).satisfied_by(ex) by {
        implies_apply(ex, spec, lift_state(r).leads_to(lift_state(q)));
        assert forall |i: nat| lift_state(p).implies(eventually(lift_state(q))).satisfied_by(#[trigger] ex.suffix(i)) by {
            let e = ex.suffix(i);
            if p(e.head()) {
                if q(e.head()) {
                    assert(e.suffix(0).head() == e.head());
                    assert(lift_state(q).satisfied_by(e.suffix(0)));
                    assert(eventually(lift_state(q)).satisfied_by(e));
                } else {
                    assert(lift_state(r).satisfied_by(e));
                    implies_apply(e, lift_state(r), eventually(lift_state(q)));
                }
            }
        }
    }
}


}
