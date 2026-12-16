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
    if bools_end == bools_start {
        rids_end == rids_start
    } else {
        if (bools[bools_end - 1].is_Some() && bools[bools_end - 1].get_Some_0() != 0) {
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

// Advance once only for an active (nonzero) request ID.
pub fn advance_rid_cursor(id: Option<u64>, cursor: usize) -> (next: usize)
    requires cursor < usize::MAX,
    ensures next == if id.is_some() && id.unwrap() != 0 { cursor as int + 1 } else { cursor as int },
{
    match id {
        Some(value) if value != 0 => cursor + 1,
        _ => cursor,
    }
}

pub proof fn rids_match_pop(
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
        bools_end == bools_start ==> {
            rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end)
        },
        bools_end > bools_start ==> {
            &&& (bools[bools_start as int].is_Some() && bools[bools_start as int].get_Some_0() != 0) ==> {
                &&& rids_start < rids_end
                &&& rids[rids_start as int] == bools[bools_start as int].get_Some_0()
                &&& rids_match(
                    bools,
                    rids,
                    (bools_start + 1) as nat,
                    bools_end,
                    (rids_start + 1) as nat,
                    rids_end,
                )
            }
            &&& (bools[bools_start as int].is_None() || bools[bools_start as int].get_Some_0() == 0) ==> {
                &&& rids_match(
                    bools,
                    rids,
                    (bools_start + 1) as nat,
                    bools_end,
                    rids_start,
                    rids_end,
                )
            }
        },
{
    rids_match_pop_helper(bools, rids, bools_start, bools_end, rids_start, rids_end);
}

proof fn rids_match_pop_helper(
    bools: Seq<Option<ReqId>>, rids: Seq<ReqId>,
    bs: nat, be: nat, rs: nat, re: nat,
)
    requires
        bs <= be <= bools.len(), rs <= re <= rids.len(),
        rids_match(bools, rids, bs, be, rs, re),
    ensures
        be > bs && bools[bs as int].is_Some() && bools[bs as int].get_Some_0() != 0 ==> {
            &&& rs < re
            &&& rids[rs as int] == bools[bs as int].get_Some_0()
            &&& rids_match(bools, rids, (bs + 1) as nat, be, (rs + 1) as nat, re)
        },
        be > bs && (bools[bs as int].is_None() || bools[bs as int].get_Some_0() == 0) ==>
            rids_match(bools, rids, (bs + 1) as nat, be, rs, re),
    decreases be - bs,
{
    reveal_with_fuel(rids_match, 2);
    if be > bs {
        if be == bs + 1 {
            reveal(rids_match);
        } else if bools[(be - 1) as int].is_Some() && bools[(be - 1) as int].get_Some_0() != 0 {
            reveal(rids_match);
            rids_match_pop_helper(bools, rids, bs, (be - 1) as nat, rs, (re - 1) as nat);
            if bools[bs as int].is_Some() && bools[bs as int].get_Some_0() != 0 {
                assert(rids_match(bools, rids, (bs + 1) as nat, be, (rs + 1) as nat, re));
            } else {
                assert(rids_match(bools, rids, (bs + 1) as nat, be, rs, re));
            }
        } else {
            reveal(rids_match);
            rids_match_pop_helper(bools, rids, bs, (be - 1) as nat, rs, re);
            if bools[bs as int].is_Some() && bools[bs as int].get_Some_0() != 0 {
                assert(rids_match(bools, rids, (bs + 1) as nat, be, (rs + 1) as nat, re));
            } else {
                assert(rids_match(bools, rids, (bs + 1) as nat, be, rs, re));
            }
        }
    }
}


}
