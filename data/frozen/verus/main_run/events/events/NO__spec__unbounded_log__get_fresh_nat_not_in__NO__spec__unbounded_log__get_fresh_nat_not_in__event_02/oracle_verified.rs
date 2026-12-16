use vstd::prelude::*;

fn main() {}
pub type ReqId=nat;
pub type NodeId=nat;
pub type LogIdx=nat;

verus!{

pub open spec fn seq_to_set<A>(seq: Seq<A>) -> Set<A> {
    Set::new(|a: A| seq.contains(a))
}

// File: spec/unbounded_log.rs
pub ghost enum CombinerState {
    Ready,
    Placed { queued_ops: Seq<ReqId> },
    LoadedLocalVersion { queued_ops: Seq<ReqId>, lversion: LogIdx },
    Loop {
        /// sequence of request ids of the local node
        queued_ops: Seq<ReqId>,
        /// version of the local replica
        lversion: LogIdx,
        /// index into the queued ops
        idx: nat,
        /// the global tail we'v read
        tail: LogIdx,
    },
    UpdatedVersion { queued_ops: Seq<ReqId>, tail: LogIdx },
}

impl CombinerState {

    pub open spec fn queued_ops(self) -> Seq<ReqId> {
        match self {
            CombinerState::Ready => Seq::empty(),
            CombinerState::Placed { queued_ops } => queued_ops,
            CombinerState::LoadedLocalVersion { queued_ops, .. } => queued_ops,
            CombinerState::Loop { queued_ops, .. } => queued_ops,
            CombinerState::UpdatedVersion { queued_ops, .. } => queued_ops,
        }
    }

}


pub open spec fn combiner_request_ids(combiners: Map<NodeId, CombinerState>) -> Set<ReqId>
    decreases combiners.dom().len(),
    when (combiners.dom().finite() && combiners.dom().len() >= 0)
    via combiner_request_ids_decreases
{
    if combiners.dom().finite() {
        if combiners.dom().len() == 0 {
            Set::empty()
        } else {
            let node_id = combiners.dom().choose();
            let req_ids = combiner_request_ids(combiners.remove(node_id));
            req_ids + seq_to_set(combiners[node_id].queued_ops())
        }
    } else {
        arbitrary()
    }
}

#[via_fn]
proof fn combiner_request_ids_decreases(combiners: Map<NodeId, CombinerState>) {
    if combiners.dom().finite() {
        if combiners.dom().len() == 0 {
        } else {
            let node_id = combiners.dom().choose();
            assert(combiners.remove(node_id).dom().len() < combiners.dom().len());  // INCOMPLETENESS weird incompleteness
        }
    } else {
    }
}

pub open spec fn combiner_request_id_fresh(
    combiners: Map<NodeId, CombinerState>,
    rid: ReqId,
) -> bool {
    forall|n| (#[trigger] combiners.contains_key(n)) ==> !combiners[n].queued_ops().contains(rid)
}

#[verifier::external_body]
pub proof fn combiner_request_ids_not_contains(combiners: Map<NodeId, CombinerState>, rid: ReqId)
    requires
        combiners.dom().finite(),
    ensures
        combiner_request_id_fresh(combiners, rid) <==> !combiner_request_ids(combiners).contains(
            rid,
        ),
    decreases combiners.dom().len(),
	{
		unimplemented!()
	}

#[verifier::external_body]
pub proof fn combiner_request_ids_finite(combiners: Map<NodeId, CombinerState>)
    requires
        combiners.dom().finite(),
    ensures
        combiner_request_ids(combiners).finite(),
    decreases combiners.dom().len(),
	{
		unimplemented!()
	}

pub closed spec fn get_fresh_nat(reqs: Set<ReqId>, combiner: Map<NodeId, CombinerState>, probe: nat) -> nat
    recommends reqs.finite() && combiner.dom().finite(),
{
    choose|n| !reqs.contains(n) && combiner_request_id_fresh(combiner, n) && n != probe
}

	#[verifier::external_body]
proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
	{
		unimplemented!()
	}

pub proof fn get_fresh_nat_not_in(reqs: Set<ReqId>, combiner: Map<NodeId, CombinerState>, probe: nat)
    requires reqs.finite(), combiner.dom().finite(),
    ensures
        !reqs.contains(get_fresh_nat(reqs, combiner, probe)),
        combiner_request_id_fresh(combiner, get_fresh_nat(reqs, combiner, probe)),
        get_fresh_nat(reqs, combiner, probe) != probe,
{
    combiner_request_ids_finite(combiner);
    let occupied = reqs + combiner_request_ids(combiner) + Set::empty().insert(probe);
    assert(occupied.finite());
    let witness = element_outside_set(occupied);
    combiner_request_ids_not_contains(combiner, witness);
    assert(!reqs.contains(witness) && combiner_request_id_fresh(combiner, witness) && witness != probe);
    reveal(get_fresh_nat);
}

// Advance the probe and reserve it before choosing a fresh mathematical id.
pub fn advance_probe(current: u64, Ghost(reqs): Ghost<Set<ReqId>>, Ghost(combiner): Ghost<Map<NodeId, CombinerState>>) -> (next: u64)
    requires current < u64::MAX, reqs.finite(), combiner.dom().finite(),
    ensures next == current + 1,
        get_fresh_nat(reqs, combiner, next as nat) != next as nat,
{
    let next = current + 1;
    proof { get_fresh_nat_not_in(reqs, combiner, next as nat); }
    next
}
}
