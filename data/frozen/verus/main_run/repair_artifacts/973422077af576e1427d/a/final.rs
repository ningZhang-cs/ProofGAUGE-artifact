use vstd::prelude::*;

fn main() {}
pub type LogIdx = int;

verus!{

// File: lib.rs
pub trait Dispatch: Sized {
    /// Type of a write operation. Operations of this type may mutate the data structure.
    /// Write operations are sent between replicas.
    type WriteOperation: Sized + Send;

    /// Type of the response of either a read or write operation.
    type Response: Sized;

    /// Type of the view of the data structure for specs and proofs.
    type View;

    spec fn init_spec() -> Self::View;

    spec fn dispatch_mut_spec(ds: Self::View, op: Self::WriteOperation) -> (
        Self::View,
        Self::Response,
    );
}

// File: spec/simple_log.rs

/// constructs the state of the data structure at a specific version given the log
///
/// This function recursively applies the update operations to the initial state of the
/// data structure and returns the state of the data structure at the given version. The
/// Nonpositive versions return the initial state; positive versions must be within the log.

pub open spec fn compute_nrstate_at_version<DT: Dispatch>(
    log: Seq<DT::WriteOperation>,
    version: LogIdx,
) -> DT::View
    recommends
        version <= log.len(),
    decreases if version > 0 { version } else { 0 },
{
    if version <= 0 {
        DT::init_spec()
    } else {
        DT::dispatch_mut_spec(
            compute_nrstate_at_version::<DT>(log, version - 1),
            log[version - 1],
        ).0
    }
}



// File: spec/linearization.rs

proof fn state_at_version_preserves_induct<DT: Dispatch>(
    a: Seq<DT::WriteOperation>,
    b: Seq<DT::WriteOperation>,
    x: DT::WriteOperation,
    i: LogIdx,
)
    requires
        b == a.push(x),
        i <= a.len(),
    ensures
        compute_nrstate_at_version::<DT>(a, i) == compute_nrstate_at_version::<DT>(b, i),
    decreases if i > 0 { i } else { 0 },
{
    if i > 0 {
        state_at_version_preserves_induct::<DT>(a, b, x, i - 1);
        assert(a[i - 1] == b[i - 1]);
    }
}

proof fn state_at_version_preserves<DT: Dispatch>(
    a: Seq<DT::WriteOperation>,
    b: Seq<DT::WriteOperation>,
    x: DT::WriteOperation,
    i: LogIdx,
)
    requires
        b == a.push(x),
        i <= a.len(),
        i <= b.len(),
    ensures
        compute_nrstate_at_version::<DT>(a, i) == compute_nrstate_at_version::<DT>(b, i),
    decreases if i > 0 { i } else { 0 },
{
    state_at_version_preserves_induct::<DT>(a, b, x, i);
}


}
