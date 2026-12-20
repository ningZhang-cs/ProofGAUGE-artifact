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
/// the log contains no entries with the given node id between the supplied indices
pub open spec fn LogRangeNoNodeId<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    start: LogIdx,
    end: LogIdx,
    node_id: NodeId,
) -> bool {
    decreases_when(start <= end);
    decreases(end - start);
    (start < end ==> {
        &&& log.contains_key(start)
        &&& log.index(start).node_id != node_id
        &&& LogRangeNoNodeId(log, start + 1, end, node_id)
    })
}

proof fn LogRangeNoNodeId_append_other<DT: Dispatch>(
    log: Map<nat, LogEntry<DT>>,
    new_log: Map<nat, LogEntry<DT>>,
    logIndexLower: nat,
    logIndexUpper: nat,
    node_id: NodeId,
    log_entry: LogEntry<DT>,
)
    requires
        logIndexLower <= logIndexUpper,
        log_entry.node_id != node_id,
        LogRangeNoNodeId(log, logIndexLower, logIndexUpper, node_id),
        new_log.contains_key(logIndexUpper),
        new_log.index(logIndexUpper) == log_entry,
        forall |i: nat| logIndexLower <= i < logIndexUpper ==>
            (#[trigger] new_log.contains_key(i) == log.contains_key(i)
             && (log.contains_key(i) ==> new_log.index(i) == log.index(i))),
    ensures
        LogRangeNoNodeId(new_log, logIndexLower, logIndexUpper + 1, node_id),
{
    append_other_helper(log, new_log, logIndexLower, logIndexUpper, node_id, log_entry);
}

proof fn append_other_helper<DT: Dispatch>(
    log: Map<nat, LogEntry<DT>>,
    new_log: Map<nat, LogEntry<DT>>,
    lower: nat,
    upper: nat,
    node_id: NodeId,
    entry: LogEntry<DT>,
)
    requires
        lower <= upper,
        entry.node_id != node_id,
        LogRangeNoNodeId(log, lower, upper, node_id),
        new_log.contains_key(upper),
        new_log.index(upper) == entry,
        forall |i: nat| lower <= i < upper ==>
            (#[trigger] new_log.contains_key(i) == log.contains_key(i)
             && (log.contains_key(i) ==> new_log.index(i) == log.index(i))),
    ensures
        LogRangeNoNodeId(new_log, lower, upper + 1, node_id),
    decreases upper - lower,
{
    if lower < upper {
        append_other_helper(log, new_log, lower + 1, upper, node_id, entry);
        assert(new_log.contains_key(lower));
        assert(new_log[lower] == log[lower]);
    } else {
        assert(lower == upper);
        assert(new_log.contains_key(lower));
        assert(new_log[lower] == entry);
        assert(LogRangeNoNodeId(new_log, lower + 1, upper + 1, node_id));
    }
    assert(LogRangeNoNodeId(new_log, lower, upper + 1, node_id));
}

}
