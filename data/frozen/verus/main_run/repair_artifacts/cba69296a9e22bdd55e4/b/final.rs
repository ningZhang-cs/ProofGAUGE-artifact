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
    /// Whether this entry corresponds to a queued update.
    pub queued: bool,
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

/// Cursor policy shared by log consumers and the matching specification.
pub open spec fn queue_cursor_after_entry(cursor: nat, local: bool, queued: bool) -> nat {
    if local && queued { cursor + 1 } else { cursor }
}

/// Advance only for local entries that represent queued updates.
pub fn advance_queue_cursor(cursor: u64, local: bool, queued: bool) -> (next: u64)
    requires local && queued ==> cursor < u64::MAX,
    ensures next as nat == queue_cursor_after_entry(cursor as nat, local, queued),
{
    if local && queued { cursor + 1 } else { cursor }
}

/// predicate that the a range in the log matches the queue of updates
pub open spec fn LogRangeMatchesQueue<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: LogIdx,
    logIndexUpper: LogIdx,
    nodeId: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
) -> bool {
    recommends([0 <= queueIndex <= queue.len(), LogContainsEntriesUpToHere(log, logIndexUpper)]);
    decreases_when(logIndexLower <= logIndexUpper);
    decreases(logIndexUpper - logIndexLower);
    // if we hit the end of the log range, we should be at the end of the queue
    &&& (logIndexLower == logIndexUpper ==> queueIndex
        == queue.len())
    // otherwise, we check the log

    &&& (logIndexLower < logIndexUpper ==> {
        &&& log.contains_key(
            logIndexLower,
        )
        // Local queued entries consume a queue item.

        &&& (log.index(logIndexLower).node_id == nodeId && log.index(logIndexLower).queued ==> {
            // there must be an entry in the queue that matches the log entry
            &&& queueIndex < queue.len()
            &&& updates.contains_key(queue.index(queueIndex as int))
            &&& updates.index(queue.index(queueIndex as int)) is Placed
            &&& updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == logIndexLower
            &&& LogRangeMatchesQueue(
                queue,
                log,
                queue_cursor_after_entry(queueIndex, log.index(logIndexLower).node_id == nodeId, log.index(logIndexLower).queued),
                logIndexLower + 1,
                logIndexUpper,
                nodeId,
                updates,
            )
        })
        // Remote and local maintenance entries do not consume a queue item.

        &&& ((log.index(logIndexLower).node_id != nodeId || !log.index(logIndexLower).queued) ==> LogRangeMatchesQueue(
            queue,
            log,
            queue_cursor_after_entry(queueIndex, log.index(logIndexLower).node_id == nodeId, log.index(logIndexLower).queued),
            logIndexLower + 1,
            logIndexUpper,
            nodeId,
            updates,
        ))
    })
}

proof fn LogRangeMatchesQueue_update_change<DT: Dispatch>(
    queue: Seq<nat>,
    log: Map<nat, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: nat,
    logIndexUpper: nat,
    nodeId: nat,
    updates1: Map<ReqId, UpdateState<DT>>,
    updates2: Map<ReqId, UpdateState<DT>>,
)
    requires
        0 <= queueIndex <= queue.len(),
        logIndexLower <= logIndexUpper,
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower,
            logIndexUpper,
            nodeId,
            updates1,
        ),
        forall|rid| #[trigger]
            updates1.contains_key(rid) ==> updates1[rid] is Placed && logIndexLower
                <= updates1[rid].arrow_Placed_idx() < logIndexUpper ==> updates2.contains_key(rid)
                && updates2[rid] === updates1[rid],
    ensures
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower,
            logIndexUpper,
            nodeId,
            updates2,
        ),
{
    LogRangeMatchesQueue_update_change_helper(queue, log, queueIndex, logIndexLower,
        logIndexUpper, nodeId, updates1, updates2);
}

proof fn LogRangeMatchesQueue_update_change_helper<DT: Dispatch>(
    queue: Seq<nat>, log: Map<nat, LogEntry<DT>>, queueIndex: nat,
    logIndexLower: nat, logIndexUpper: nat, nodeId: nat,
    updates1: Map<ReqId, UpdateState<DT>>, updates2: Map<ReqId, UpdateState<DT>>,
)
    requires
        queueIndex <= queue.len(),
        logIndexLower <= logIndexUpper,
        LogRangeMatchesQueue(queue, log, queueIndex, logIndexLower, logIndexUpper, nodeId, updates1),
        forall|rid| #[trigger] updates1.contains_key(rid) ==> updates1[rid] is Placed
            && logIndexLower <= updates1[rid].arrow_Placed_idx() < logIndexUpper
            ==> updates2.contains_key(rid) && updates2[rid] === updates1[rid],
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, logIndexLower, logIndexUpper, nodeId, updates2),
    decreases logIndexUpper - logIndexLower,
{
    if logIndexLower < logIndexUpper {
        if log[logIndexLower].node_id == nodeId && log[logIndexLower].queued {
            let rid = queue[queueIndex as int];
            assert(updates2.contains_key(rid) && updates2[rid] === updates1[rid]);
            LogRangeMatchesQueue_update_change_helper(queue, log, queueIndex + 1,
                logIndexLower + 1, logIndexUpper, nodeId, updates1, updates2);
        } else {
            LogRangeMatchesQueue_update_change_helper(queue, log, queueIndex,
                logIndexLower + 1, logIndexUpper, nodeId, updates1, updates2);
        }
    }
}

}
