use vstd::prelude::*;

fn main() {}
pub type ReqId=nat;
pub type NodeId=nat;
pub type LogIdx=nat;

verus!{

// Request ID zero is reserved for control messages, and is not tracked as work.
pub open spec fn request_id_is_tracked(rid: ReqId) -> bool {
    rid > 0
}

pub fn is_tracked_request(rid: u64) -> (result: bool)
    ensures result == request_id_is_tracked(rid as nat)
{
    rid != 0
}

// File: spec/utils.rs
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
            req_ids + Set::new(|rid: ReqId| request_id_is_tracked(rid) && combiners[node_id].queued_ops().contains(rid))
        }
    } else {
        arbitrary()
    }
}

pub open spec fn combiner_request_id_fresh(
    combiners: Map<NodeId, CombinerState>,
    rid: ReqId,
) -> bool {
    forall|n| (#[trigger] combiners.contains_key(n)) ==> (request_id_is_tracked(rid) ==> !combiners[n].queued_ops().contains(rid))
}

proof fn fresh_equiv(combiners: Map<NodeId, CombinerState>, rid: ReqId)
    requires combiners.dom().finite(),
    ensures combiner_request_id_fresh(combiners, rid) <==> !combiner_request_ids(combiners).contains(rid),
    decreases combiners.dom().len(),
{
    if combiners.dom().len() == 0 {
        assert forall|n: NodeId| #[trigger] combiners.contains_key(n) implies !combiners[n].queued_ops().contains(rid) by {
            assert(combiners.dom().contains(n));
            assert(combiners.dom().len() > 0);
        }
    } else {
        let n = combiners.dom().choose();
        let rest = combiners.remove(n);
        assert(combiners.dom().contains(n));
        assert(rest.dom().finite());
        assert(rest.dom().len() < combiners.dom().len());
        fresh_equiv(rest, rid);
        if request_id_is_tracked(rid) {
        assert(combiner_request_id_fresh(combiners, rid) <==> (combiner_request_id_fresh(rest, rid) && !combiners[n].queued_ops().contains(rid))) by {
            if combiner_request_id_fresh(combiners, rid) {
                assert forall|k: NodeId| #[trigger] rest.contains_key(k) implies !rest[k].queued_ops().contains(rid) by {
                    assert(combiners.contains_key(k));
                    assert(rest[k] == combiners[k]);
                }
            }
            if combiner_request_id_fresh(rest, rid) && !combiners[n].queued_ops().contains(rid) {
                assert forall|k: NodeId| #[trigger] combiners.contains_key(k) implies !combiners[k].queued_ops().contains(rid) by {
                    if k != n {
                        assert(rest.contains_key(k));
                        assert(rest[k] == combiners[k]);
                    }
                }
            }
        }
        } else {
            assert(combiner_request_id_fresh(rest, rid));
            assert(combiner_request_id_fresh(combiners, rid));
            assert(!combiner_request_ids(rest).contains(rid));
            assert(!Set::new(|r: ReqId| request_id_is_tracked(r) && combiners[n].queued_ops().contains(r)).contains(rid));
        }
    }
}

pub proof fn combiner_request_ids_not_contains(combiners: Map<NodeId, CombinerState>, rid: ReqId)
    requires
        combiners.dom().finite(),
    ensures
        combiner_request_id_fresh(combiners, rid) <==> !combiner_request_ids(combiners).contains(
            rid,
        ),
{
    fresh_equiv(combiners, rid);
}
}
