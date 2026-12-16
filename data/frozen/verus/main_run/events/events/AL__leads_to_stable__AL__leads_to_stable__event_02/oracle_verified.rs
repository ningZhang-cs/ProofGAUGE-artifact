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

pub open spec fn later<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.satisfied_by(ex.suffix(1)))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn leads_to_unfold<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires p.leads_to(q).satisfied_by(ex),
    ensures forall |i: nat| p.implies(eventually(q)).satisfied_by(#[trigger] ex.suffix(i)),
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
proof fn next_preserves_inv_rec<T>(ex: Execution<T>, next: TempPred<T>, inv: TempPred<T>, i: nat)
    requires
        inv.satisfied_by(ex),
        forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)),
        forall |idx| inv.satisfied_by(#[trigger] ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx))
            ==> inv.satisfied_by(ex.suffix(idx + 1)),
    ensures inv.satisfied_by(ex.suffix(i)),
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

pub open spec fn all_prefix(f: spec_fn(nat) -> bool, n: nat) -> bool {
    forall |i: nat| i < n ==> #[trigger] f(i)
}

pub open spec fn always_through<T>(p: TempPred<T>, n: nat) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| all_prefix(|i: nat| p.satisfied_by(ex.suffix(i)), n))
}

pub fn check_observations(values: &Vec<bool>) -> (result: bool)
    ensures result == all_prefix(|i: nat| values@[i as int], values@.len())
{
    let mut i: usize = 0;
    let mut result = true;
    while i < values.len()
        invariant
            i <= values.len(),
            result == all_prefix(|j: nat| values@[j as int], i as nat),
        decreases values.len() - i
    {
        let ghost old_i = i;
        let ghost old_result = result;
        result = result && values[i];
        i = i + 1;
        let ghost f = |k: nat| values@[k as int];
        assert forall |j: nat| result && j < i as nat implies #[trigger] f(j) by {
            if result {
                if j < old_i as nat {
                    assert(all_prefix(|k: nat| values@[k as int], old_i as nat));
                    assert((|k: nat| values@[k as int])(j));
                    assert(values@[j as int]);
                } else {
                    assert(j == old_i as nat);
                    assert(values@[old_i as int]);
                }
            }
        }
        proof { if !old_result {
            assert(!all_prefix(|j: nat| values@[j as int], old_i as nat));
            let j = choose |j: nat| j < old_i as nat && !values@[j as int];
            assert(!values@[j as int]);
            assert(!(|k: nat| values@[k as int])(j));
        }
        if old_result && !result {
            assert(!values@[old_i as int]);
            assert(!(|k: nat| values@[k as int])(old_i as nat));
        }
        assert(result == all_prefix(|j: nat| values@[j as int], i as nat));
        }
    }
    result
}

pub proof fn leads_to_stable<T>(spec: TempPred<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, horizon: nat)
    requires
        spec.entails(always(q.and(next).implies(later(q)))),
        spec.entails(always(next)),
        spec.entails(p.leads_to(q)),
    ensures spec.entails(p.leads_to(always(q))),
        spec.entails(p.leads_to(always_through(q, horizon))),
{
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies p.leads_to(always(q)).satisfied_by(ex) by {
        implies_apply(ex, spec, always(q.and(next).implies(later(q))));
        implies_apply(ex, spec, always(next));
        implies_apply(ex, spec, p.leads_to(q));
        leads_to_unfold(ex, p, q);
        assert forall |i: nat| p.implies(eventually(always(q))).satisfied_by(#[trigger] ex.suffix(i)) by {
            let ei = ex.suffix(i);
            if p.satisfied_by(ei) {
                implies_apply(ei, p, eventually(q));
                let j = eventually_choose_witness(ei, q);
                let ej = ei.suffix(j);
                assert(q.satisfied_by(ej));
                assert forall |k: nat| next.satisfied_by(#[trigger] ej.suffix(k)) by {
                    execution_equality(ej.suffix(k), ex.suffix(i + j + k));
                }
                assert forall |k: nat| q.satisfied_by(#[trigger] ej.suffix(k)) && next.satisfied_by(ej.suffix(k)) implies q.satisfied_by(ej.suffix(k + 1)) by {
                    execution_equality(ej.suffix(k), ex.suffix(i + j + k));
                    execution_equality(ej.suffix(k).suffix(1), ej.suffix(k + 1));
                    implies_apply(ex.suffix(i + j + k), q.and(next), later(q));
                }
                assert forall |k: nat| q.satisfied_by(#[trigger] ej.suffix(k)) by {
                    next_preserves_inv_rec(ej, next, q, k);
                }
                eventually_proved_by_witness(ei, always(q), j);
            }
        }
    }
    assert forall |ex: Execution<T>| spec.satisfied_by(ex) implies p.leads_to(always_through(q, horizon)).satisfied_by(ex) by {
        assert forall |i: nat| p.implies(eventually(always_through(q, horizon))).satisfied_by(#[trigger] ex.suffix(i)) by {
            let ei = ex.suffix(i);
            if p.satisfied_by(ei) {
                implies_apply(ei, p, eventually(always(q)));
                let j = eventually_choose_witness(ei, always(q));
                assert(always_through(q, horizon).satisfied_by(ei.suffix(j)));
                eventually_proved_by_witness(ei, always_through(q, horizon), j);
            }
        }
    }
}


}
