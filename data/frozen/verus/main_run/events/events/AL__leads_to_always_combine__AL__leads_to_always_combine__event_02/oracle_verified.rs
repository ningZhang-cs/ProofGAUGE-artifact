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


pub open spec fn later_index_spec(a: u64, b: u64) -> u64 {
    if a >= b { a } else { b }
}

pub fn later_index(a: u64, b: u64) -> (result: u64)
    ensures result == later_index_spec(a, b)
{
    if a >= b { a } else { b }
}

pub open spec fn within<T>(p: TempPred<T>, limit: u64) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| i <= limit && #[trigger] p.satisfied_by(ex.suffix(i)))
}

proof fn combine_core<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        spec.entails(p.leads_to(always(q))),
        spec.entails(p.leads_to(always(r))),
    ensures
        spec.entails(p.leads_to(always(q.and(r)))),
        spec.entails(p.leads_to(always(q).and(always(r)))),
{
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
        p.leads_to(always(q.and(r))).satisfied_by(ex) by {
        implies_apply(ex, spec, p.leads_to(always(q)));
        implies_apply(ex, spec, p.leads_to(always(r)));
        assert forall |k: nat| p.implies(eventually(always(q.and(r)))).satisfied_by(ex.suffix(k)) by {
            let e = ex.suffix(k);
            if p.satisfied_by(e) {
                assert(p.leads_to(always(q)).satisfied_by(ex));
                assert(p.leads_to(always(r)).satisfied_by(ex));
                assert(p.implies(eventually(always(q))).satisfied_by(e));
                assert(p.implies(eventually(always(r))).satisfied_by(e));
                implies_apply(e, p, eventually(always(q)));
                implies_apply(e, p, eventually(always(r)));
                assert(eventually(always(q)).satisfied_by(e));
                assert(eventually(always(r)).satisfied_by(e));
                let i = choose |i: nat| always(q).satisfied_by(e.suffix(i));
                let j = choose |j: nat| always(r).satisfied_by(e.suffix(j));
                let m: nat = if i >= j { i } else { j };
                always_propagate_forwards(e.suffix(i), q, (m - i) as nat);
                always_propagate_forwards(e.suffix(j), r, (m - j) as nat);
                assert(e.suffix(i).suffix((m-i) as nat) == e.suffix(m)) by {
                    execution_equality(e.suffix(i).suffix((m-i) as nat), e.suffix(m));
                }
                assert(e.suffix(j).suffix((m-j) as nat) == e.suffix(m)) by {
                    execution_equality(e.suffix(j).suffix((m-j) as nat), e.suffix(m));
                }
                always_and_equality(q, r);
                assert(always(q.and(r)).satisfied_by(e.suffix(m)));
                eventually_proved_by_witness(e, always(q.and(r)), m);
            }
        }
    }
    always_and_equality(q, r);
}


pub proof fn leads_to_always_combine<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>, a: u64, b: u64)
    requires
        spec.entails(p.leads_to(always(q))),
        spec.entails(p.leads_to(always(r))),
        spec.entails(always(p.implies(within(always(q), a)))),
        spec.entails(always(p.implies(within(always(r), b)))),
    ensures
        spec.entails(p.leads_to(always(q.and(r)))),
        spec.entails(p.leads_to(always(q).and(always(r)))),
        spec.entails(always(p.implies(within(always(q.and(r)), later_index_spec(a, b))))),
{
    combine_core(spec, p, q, r);
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies
        always(p.implies(within(always(q.and(r)), later_index_spec(a,b)))).satisfied_by(ex) by {
        implies_apply(ex, spec, always(p.implies(within(always(q), a))));
        implies_apply(ex, spec, always(p.implies(within(always(r), b))));
        assert forall |k: nat| p.implies(within(always(q.and(r)), later_index_spec(a,b))).satisfied_by(ex.suffix(k)) by {
            let e = ex.suffix(k);
            if p.satisfied_by(e) {
                assert(p.implies(within(always(q),a)).satisfied_by(e));
                assert(p.implies(within(always(r),b)).satisfied_by(e));
                implies_apply(e,p,within(always(q),a));
                implies_apply(e,p,within(always(r),b));
                let i = choose |i: nat| i <= a && always(q).satisfied_by(e.suffix(i));
                let j = choose |j: nat| j <= b && always(r).satisfied_by(e.suffix(j));
                let m: nat = if i >= j { i } else { j };
                assert(m <= later_index_spec(a,b));
                always_propagate_forwards(e.suffix(i), q, (m-i) as nat);
                always_propagate_forwards(e.suffix(j), r, (m-j) as nat);
                execution_equality(e.suffix(i).suffix((m-i) as nat), e.suffix(m));
                execution_equality(e.suffix(j).suffix((m-j) as nat), e.suffix(m));
                always_and_equality(q,r);
                assert(always(q.and(r)).satisfied_by(e.suffix(m)));
            }
        }
    }
}

}
