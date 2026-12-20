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

/// The exclusive tail after appending two entries.
pub open spec fn append_pair_end(tail: nat) -> nat { tail + 2 }

/// Reserve two consecutive slots for a pair of entries.
pub fn append_pair_indices(tail: u64) -> (slots: (u64, u64, u64))
    requires tail <= u64::MAX - 2,
    ensures slots.0 == tail, slots.1 == tail + 1, slots.2 as nat == append_pair_end(tail as nat),
{
    (tail, tail + 1, tail + 2)
}

proof fn append_other_induction<DT: Dispatch>(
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
        new_log === log.insert(upper, entry),
    ensures
        LogRangeNoNodeId(new_log, lower, upper + 1, node_id),
    decreases upper - lower,
{
    reveal_with_fuel(LogRangeNoNodeId, 2);
    if lower < upper {
        assert(log.contains_key(lower));
        assert(log[lower].node_id != node_id);
        assert(new_log.contains_key(lower));
        assert(new_log[lower] == log[lower]);
        append_other_induction(log, new_log, lower + 1, upper, node_id, entry);
    } else {
        assert(lower == upper);
        assert(new_log.contains_key(lower));
        assert(new_log[lower] == entry);
    }
}

proof fn LogRangeNoNodeId_append_other<DT: Dispatch>(
    log: Map<nat, LogEntry<DT>>,
    new_log: Map<nat, LogEntry<DT>>,
    logIndexLower: nat,
    logIndexUpper: nat,
    node_id: NodeId,
    log_entry: LogEntry<DT>,
    second_entry: LogEntry<DT>,
)
    requires
        logIndexLower <= logIndexUpper,
        log_entry.node_id != node_id,
        second_entry.node_id != node_id,
        LogRangeNoNodeId(log, logIndexLower, logIndexUpper, node_id),
        new_log === log.insert(logIndexUpper, log_entry).insert(logIndexUpper + 1, second_entry),
    ensures
        LogRangeNoNodeId(new_log, logIndexLower, append_pair_end(logIndexUpper), node_id),
{
    let intermediate = log.insert(logIndexUpper, log_entry);
    append_other_induction(log, intermediate, logIndexLower, logIndexUpper, node_id, log_entry);
    append_other_induction(intermediate, new_log, logIndexLower, logIndexUpper + 1, node_id, second_entry);
}

}
