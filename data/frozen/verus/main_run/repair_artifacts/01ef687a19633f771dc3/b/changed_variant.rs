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

pub proof fn rids_match_add_none(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end),
        bools_end == bools.len() ==> rids_match(bools.push(Option::None), rids, bools_start, (bools_end + 1) as nat, rids_start, rids_end),
{
    rids_match_add_none_induct(bools, rids, bools_start, bools_end, rids_start, rids_end);
}

proof fn rids_match_add_none_induct(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        bools_start <= bools_end <= bools.len(),
        rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end > bools_start {
        assert(bools.push(Option::None)[bools_end - 1] == bools[bools_end - 1]);
        if bools[bools_end - 1].is_Some() {
            rids_match_add_none_induct(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat);
        } else {
            rids_match_add_none_induct(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end);
        }
    }
}



pub fn append_empty_slot(mut slots: Vec<Option<ReqId>>, rids: &Vec<ReqId>, start: usize, rid_start: usize, rid_end: usize) -> (result: Vec<Option<ReqId>>)
    requires
        start <= slots.len(),
        rid_start <= rid_end <= rids.len(),
        rids_match(slots@, rids@, start as nat, slots.len() as nat, rid_start as nat, rid_end as nat),
    ensures
        result@ == slots@.push(None),
        rids_match(result@, rids@, start as nat, result.len() as nat, rid_start as nat, rid_end as nat),
{
    proof { rids_match_add_none(slots@, rids@, start as nat, slots.len() as nat, rid_start as nat, rid_end as nat); }
    slots.push(None);
    slots
}

}