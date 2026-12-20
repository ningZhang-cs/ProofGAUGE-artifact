use vstd::prelude::*;

fn main() {}
pub type ReqId = nat;

verus!{

// File: exec/utils.rs
pub open spec fn rids_match(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
) -> bool
    decreases bools_end - bools_start,
    when 0 <= bools_start <= bools_end <= bools.len() && 0 <= rids_start <= rids_end <= rids.len()
{
    if bools_start == bools_end {
        rids_start == rids_end
    } else if bools[bools_start as int].is_Some() {
        &&& rids_start < rids_end
        &&& rids[rids_start as int] == bools[bools_start as int].get_Some_0()
        &&& rids_match(bools, rids, (bools_start + 1) as nat, bools_end,
                      (rids_start + 1) as nat, rids_end)
    } else {
        rids_match(bools, rids, (bools_start + 1) as nat, bools_end, rids_start, rids_end)
    }
}

pub proof fn rids_match_add_rid(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
    decreases bools_end - bools_start,
{
    if bools_end > bools_start {
        if bools[bools_start as int].is_Some() {
            rids_match_add_rid(
                bools, rids, (bools_start + 1) as nat, bools_end,
                (rids_start + 1) as nat, rids_end, rid,
            );
        } else {
            rids_match_add_rid(
                bools, rids, (bools_start + 1) as nat, bools_end,
                rids_start, rids_end, rid,
            );
        }
    }
}


}
