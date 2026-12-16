use vstd::prelude::*;

fn main() {}
pub type ReqId = u64;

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
    if bools_end == bools_start {
        rids_end == rids_start
    } else {
        if bools[bools_end - 1].is_Some() {
            &&& rids_end > rids_start
            &&& rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            &&& rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            )
        } else {
            rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end)
        }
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
        bools_end == bools.len() && rids_end == rids.len() ==> rids_match(
            bools.push(Some(rid)), rids.push(rid), bools_start,
            (bools_end + 1) as nat, rids_start, (rids_end + 1) as nat),
    decreases bools_end - bools_start,
{
    if bools_end == bools.len() && rids_end == rids.len() {
        assert(bools.push(Some(rid))[bools_end as int] == Some(rid));
        assert(rids.push(rid)[rids_end as int] == rid);
    }
    if bools_end > bools_start {
        if bools[bools_end - 1].is_Some() {
            rids_match_add_rid(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat, rid);
        } else {
            rids_match_add_rid(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end, rid);
        }
    }
    assert(rids_match(bools.push(Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    if bools_end == bools.len() && rids_end == rids.len() {
        reveal_with_fuel(rids_match, 2);
        assert(rids_match(bools.push(Some(rid)), rids.push(rid), bools_start,
            (bools_end + 1) as nat, rids_start, (rids_end + 1) as nat));
    }
}


// Append a newly issued request to both logs atomically.
pub fn append_request(bools: &mut Vec<Option<ReqId>>, rids: &mut Vec<ReqId>, rid: ReqId)
    requires rids_match(old(bools)@, old(rids)@, 0, old(bools)@.len() as nat, 0, old(rids)@.len() as nat),
    ensures rids_match(bools@, rids@, 0, bools@.len() as nat, 0, rids@.len() as nat),
{
    let ghost old_bools = bools@;
    let ghost old_rids = rids@;
    bools.push(Some(rid));
    rids.push(rid);
    proof {
        rids_match_add_rid(old_bools, old_rids, 0, old_bools.len() as nat, 0, old_rids.len() as nat, rid);
    }
}

}