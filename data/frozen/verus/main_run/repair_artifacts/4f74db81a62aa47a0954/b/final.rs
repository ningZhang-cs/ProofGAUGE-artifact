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
{
    helper(bools, rids, bools_start, bools_end, rids_start, rids_end, rid);
}

proof fn helper(
        bools: Seq<Option<ReqId>>, rids: Seq<ReqId>,
        bs: nat, be: nat, rs: nat, re: nat, rid: ReqId,
    )
        requires
            bs <= be <= bools.len(), rs <= re <= rids.len(),
            rids_match(bools, rids, bs, be, rs, re),
        ensures
            rids_match(bools.push(Some(rid)), rids.push(rid), bs, be, rs, re),
        decreases be - bs,
    {
        if be > bs {
            if bools[be - 1].is_Some() {
                helper(bools, rids, bs, (be - 1) as nat, rs, (re - 1) as nat, rid);
            } else {
                helper(bools, rids, bs, (be - 1) as nat, rs, re, rid);
            }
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
