use vstd::prelude::*;

fn main() {}
pub type ReqId=nat;
pub type NodeId=nat;
pub type LogIdx=nat;

verus!{

pub trait Dispatch: Sized {
    /// Type of a read-only operation. Operations of this type do not mutate the data structure.
    type ReadOperation: Sized;

    /// Type of a write operation. Operations of this type may mutate the data structure.
    /// Write operations are sent between replicas.
    type WriteOperation: Sized + Send;

    /// Type of the response of either a read or write operation.
    type Response: Sized;

    /// Type of the view of the data structure for specs and proofs.
    type View;
}

// File: spec/types.rs
/// This represents an entry in the abstract log
pub tracked struct LogEntry<DT: Dispatch> {
    pub op: DT::WriteOperation,
    pub node_id: NodeId,
}


// File: spec/unbounded_log.rs
pub ghost enum UpdateState<DT: Dispatch> {
    /// upated request has entered the system
    Init { op: DT::WriteOperation },
    /// update has been placed into the log
    Placed { op: DT::WriteOperation, idx: LogIdx },
    /// the update has been applied to the data structure
    Applied { ret: DT::Response, idx: LogIdx },
    /// the update is ready to be returned
    Done { ret: DT::Response, idx: LogIdx },
}

/// the log contains all entries up to, but not including the provided end
pub open spec fn LogContainsEntriesUpToHere<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    end: LogIdx,
) -> bool {
    forall|i: nat| 0 <= i < end ==> log.contains_key(i)
}

/// Match a log range against the remaining (unconsumed) queue.
pub open spec fn LogRangeMatchesQueueSuffix<DT: Dispatch>(
    remaining: Seq<ReqId>, log: Map<LogIdx, LogEntry<DT>>,
    lower: LogIdx, upper: LogIdx, node_id: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
) -> bool {
    decreases_when(lower <= upper);
    decreases(upper - lower);
    &&& (lower == upper ==> remaining.len() == 0)
    &&& (lower < upper ==> {
        &&& log.contains_key(lower)
        &&& (log[lower].node_id == node_id ==> {
            &&& remaining.len() > 0
            &&& updates.contains_key(remaining[0])
            &&& updates[remaining[0]] is Placed
            &&& updates[remaining[0]].arrow_Placed_idx() == lower
            &&& LogRangeMatchesQueueSuffix(remaining.skip(1), log, lower + 1, upper, node_id, updates)
        })
        &&& (log[lower].node_id != node_id ==>
            LogRangeMatchesQueueSuffix(remaining, log, lower + 1, upper, node_id, updates))
    })
}

/// Match the unconsumed suffix of the queue to the log range.
pub open spec fn LogRangeMatchesQueue<DT: Dispatch>(
    queue: Seq<ReqId>, log: Map<LogIdx, LogEntry<DT>>, queueIndex: nat,
    logIndexLower: LogIdx, logIndexUpper: LogIdx, nodeId: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
) -> bool {
    recommends([0 <= queueIndex <= queue.len(), LogContainsEntriesUpToHere(log, logIndexUpper)]);
    LogRangeMatchesQueueSuffix(queue.skip(queueIndex as int), log, logIndexLower, logIndexUpper, nodeId, updates)
}

proof fn lemma_append_other<DT: Dispatch>(
    remaining: Seq<ReqId>, log: Map<LogIdx, LogEntry<DT>>,
    new_log: Map<LogIdx, LogEntry<DT>>, lower: nat, upper: nat,
    node_id: NodeId, updates: Map<ReqId, UpdateState<DT>>,
    new_updates: Map<ReqId, UpdateState<DT>>, new_rid: ReqId,
    log_entry: LogEntry<DT>,
)
    requires
        lower <= upper,
        log_entry.node_id != node_id,
        !remaining.contains(new_rid),
        forall|rid| #[trigger] updates.contains_key(rid) && rid != new_rid ==>
            new_updates.contains_key(rid) && new_updates[rid] === updates[rid],
        LogRangeMatchesQueueSuffix(remaining, log, lower, upper, node_id, updates),
        new_log === log.insert(upper, log_entry),
    ensures
        LogRangeMatchesQueueSuffix(remaining, new_log, lower, upper + 1, node_id, new_updates),
    decreases upper - lower,
{
    reveal(LogRangeMatchesQueueSuffix);
    if lower == upper {
        assert(remaining.len() == 0);
        assert(new_log[upper] === log_entry);
        assert(LogRangeMatchesQueueSuffix(remaining, new_log, upper + 1, upper + 1, node_id, new_updates));
    } else {
        assert(new_log[lower] === log[lower]);
        if log[lower].node_id == node_id {
            assert(remaining.contains(remaining[0]));
            assert(remaining[0] != new_rid);
            assert(!remaining.skip(1).contains(new_rid));
            lemma_append_other(remaining.skip(1), log, new_log, lower + 1, upper,
                node_id, updates, new_updates, new_rid, log_entry);
        } else {
            lemma_append_other(remaining, log, new_log, lower + 1, upper,
                node_id, updates, new_updates, new_rid, log_entry);
        }
    }
}

proof fn LogRangeMatchesQueue_append_other_augment<DT: Dispatch>(
    queue: Seq<nat>,
    log: Map<nat, LogEntry<DT>>,
    new_log: Map<nat, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: nat,
    logIndexUpper: nat,
    node_id: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
    new_updates: Map<ReqId, UpdateState<DT>>,
    new_rid: ReqId,
    log_entry: LogEntry<DT>,
)
    requires
        0 <= queueIndex <= queue.len(),
        logIndexLower <= logIndexUpper,
        log_entry.node_id != node_id,
        new_updates.contains_key(new_rid),
        new_updates.index(new_rid) === (UpdateState::Placed {
            op: log_entry.op,
            idx: logIndexUpper,
        }),
        !queue.contains(new_rid),
        forall|rid| #[trigger]
            updates.contains_key(rid) && rid != new_rid ==> new_updates.contains_key(rid)
                && new_updates[rid] === updates[rid],
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower,
            logIndexUpper,
            node_id,
            updates,
        ),
        new_log === log.insert(logIndexUpper, log_entry),
    ensures
        LogRangeMatchesQueue(
            queue,
            new_log,
            queueIndex,
            logIndexLower,
            logIndexUpper + 1,
            node_id,
            new_updates,
        ),
{
    assert(!queue.skip(queueIndex as int).contains(new_rid));
    lemma_append_other(queue.skip(queueIndex as int), log, new_log, logIndexLower,
        logIndexUpper, node_id, updates, new_updates, new_rid, log_entry);
}
}
